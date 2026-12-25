module

import Espal
meta import Espal

/-!
Tests for prepared queries. A lean-linq query is compiled for Postgres with numbered placeholders,
each request fills them from its parameters, and the rows that come back are read against the
query's schema. `lake exe postgres-test` runs the same queries against a database.
-/

open Espal LeanLinq

namespace QueryPreparedTests

abbrev Users : Schema :=
  [("Id", .int), ("Name", .string), ("Org", .int), ("Age", .null .int)]

abbrev Db : Ctx :=
  { tables := [("Users", Users)], params := [("org", .int), ("after", .string)] }

/-- The columns that `inOrgQuery` selects. -/
abbrev Row : Schema :=
  [("Id", .int), ("Name", .string), ("Age", .null .int)]

def users : Table "Users" Users :=
  ⟨⟩

def inOrgQuery :=
  query! Db{
    from u in users
    where u["Org"] ==. SqlExpr.param "org"
    where u["Name"] >. SqlExpr.param "after"
    where u["Age"] >. 18
    orderBy u["Name"].asc
    select ![u["Id"].as "Id", u["Name"].as "Name", u["Age"].as "Age"]}

def inOrg :=
  prepare% inOrgQuery

def usersInOrg :=
  prepared% inOrgQuery

/-! The text has a numbered placeholder with a cast for each parameter and each literal. -/

#guard
  inOrg.sql ==
    "SELECT \"a0\".\"Id\" AS \"Id\", \"a0\".\"Name\" AS \"Name\", \"a0\".\"Age\" AS \"Age\" FROM \"Users\" \"a0\" WHERE (\"a0\".\"Org\" = $1::int4) AND (\"a0\".\"Name\" > $2::text) AND (\"a0\".\"Age\" > $3::int4) ORDER BY \"a0\".\"Name\" ASC NULLS FIRST"

#guard inOrg.slots == [.named "org", .named "after", .literal "18"]

-- `prepare%` gives what `Query.prepare?` gives.
#guard (Query.prepare? inOrgQuery).toOption == some inOrg

/-! A statement holds the text and the values, in the placeholders' order. -/

#guard
  inOrg.statement (.cons 7 (.cons "m" .nil)) == { sql := inOrg.sql, params := #["7", "m", "18"] }

-- A value that looks like SQL is one parameter, and the text stays the same.
#guard
  inOrg.statement (.cons (-3) (.cons "'; DROP TABLE \"Users\"; --" .nil)) ==
    { sql := inOrg.sql, params := #["-3", "'; DROP TABLE \"Users\"; --", "18"] }

-- A parameter used twice has one placeholder.
def twiceQuery :=
  query! Db{
    from u in users
    where u["Org"] ==. SqlExpr.param "org"
    where u["Id"] >. SqlExpr.param "org"
    select ![u["Id"].as "Id"]}

#guard (prepare% twiceQuery).slots == [.named "org"]

#guard
  (prepare% twiceQuery).sql.endsWith "(\"a0\".\"Org\" = $1::int4) AND (\"a0\".\"Id\" > $1::int4)"

-- The second declared parameter alone, so the slot's order isn't the declared order.
def afterQuery :=
  query! Db{
    from u in users
    where u["Name"] >. SqlExpr.param "after"
    select ![u["Id"].as "Id"]}

#guard ((prepare% afterQuery).statement (.cons 7 (.cons "m" .nil))).params == #["m"]

/-! Each literal's text and cast. -/

def literalsQuery :=
  query! Db{
    from u in users
    where u["Name"] ==. "it's"
    where u["Id"] ==. 5
    select ![u["Id"].as "Id"]}

#guard (prepare% literalsQuery).slots == [.literal "it's", .literal "5"]

#guard
  (prepare% literalsQuery).sql.endsWith
    "(\"a0\".\"Name\" = $1::text) AND (\"a0\".\"Id\" = $2::int4)"

#guard
  [SqlPrim.int, .long, .double, .decimal, .string, .bool, .dateTime, .guid].map pgType ==
    ["int4", "int8", "float8", "numeric", "text", "bool", "timestamp", "uuid"]

#guard literal? (.bool true) == some ("1", "bool")

#guard literal? (.long (-9000000000)) == some ("-9000000000", "int8")

#guard literal? .null == none

/-! A nullable parameter is refused, when the program builds and when it runs. -/

abbrev Nullable : Ctx :=
  { tables := [("Users", Users)], params := [("age", .null .int)] }

def nullableQuery :=
  Query.from' (ts := Nullable) users

#guard (Query.prepare? nullableQuery).toOption.isNone

#guard
  match Query.prepare? nullableQuery with
  | .error (.nullable "age") => true
  | _ => false

/--
error: this query can't be prepared for Postgres.
`#eval Espal.Query.prepare? q` shows why. A nullable parameter is one cause.
-/
#guard_msgs in
example :=
  prepare% nullableQuery

-- A query that holds a variable can't be prepared while the program builds.
/--
error: this query can't be prepared for Postgres.
`#eval Espal.Query.prepare? q` shows why. A nullable parameter is one cause.
-/
#guard_msgs in
example (name : String) :=
  prepare% (Query.from' (ts := Db) users |>.where' fun u => u["Name"] ==. SqlExpr.str name)

/-! Rows are read against the schema. -/

/-- The rows of `inOrg` for one answer. -/
def read (rows : Rows) : Except String (List (Values Row)) :=
  inOrg.rows? rows

#guard
  (read #[#[some "1", some "Ada", some "36"], #[some "2", some "Bo", none]]).toOption ==
    some [.cons 1 (.cons "Ada" (.cons (some 36) .nil)), .cons 2 (.cons "Bo" (.cons none .nil))]

#guard (read #[]).toOption == some []

-- A null where the schema allows none, text that is no number, and a row of the wrong width.
#guard (read #[#[none, some "Ada", none]]).toOption.isNone

#guard (read #[#[some "x", some "Ada", none]]).toOption.isNone

#guard (read #[#[some "1", some "Ada"]]).toOption.isNone

#guard (read #[#[some "1", some "Ada", none, none]]).toOption.isNone

/-! Running a query sends one statement that reads, and gives typed rows or the refusal. -/

/-- What `usersInOrg` gives and sends when the database answers `answer`. -/
def run (answer : Answer) : Except QueryError (List (Values Row)) × List Statement :=
  let (result, world) :=
    (usersInOrg (after := "m") (org := 7)).eval { clock := 0, answers := [answer] }
  (result, world.sent)

#guard
  (run (.ok #[#[some "1", some "Ada", none]])).1.toOption ==
    some [.cons 1 (.cons "Ada" (.cons none .nil))]

#guard (run (.ok #[])).2 == [{ sql := inOrg.sql, params := #["7", "m", "18"] }]

#guard
  match (run (.error (.unique "users_pkey"))).1 with
  | .error (.refused (.unique "users_pkey")) => true
  | _ => false

#guard
  match (run (.ok #[#[some "x", some "Ada", none]])).1 with
  | .error (.unreadable _) => true
  | _ => false

-- A prepared query only reads, so it writes nothing.
#guard ((usersInOrg (after := "m") (org := 7)).eval { clock := 0 }).2.written == []

-- A query with no parameter is a value, not a function.
abbrev Plain : Ctx :=
  { tables := [("Users", Users)] }

def everyoneQuery :=
  Query.from' (ts := Plain) users

def everyone :=
  prepared% everyoneQuery

#guard (Eff.eval everyone { clock := 0 }).2.sent.length == 1

end QueryPreparedTests
