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

abbrev Plain : Ctx :=
  { tables := [("Users", Users)] }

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

/-! A query that uses a nullable parameter is refused, when the program builds and when it runs. -/

abbrev Nullable : Ctx :=
  { tables := [("Users", Users)], params := [("age", .null .int), ("org", .int)] }

def nullableQuery :=
  query! Nullable{
    from u in users
    where u["Age"] ==. SqlExpr.param "age"
    select ![u["Id"].as "Id"]}

#guard
  match Query.prepare? nullableQuery with
  | .error (.nullable "age") => true
  | _ => false

/--
error: `Query.prepare?` refuses this query, so it can't be prepared for Postgres.
`#eval Espal.Query.prepare? q` shows why. A nullable parameter is one cause.
-/
#guard_msgs in
example :=
  prepare% nullableQuery

-- A nullable parameter that the query never uses doesn't stop it.
def besideNullableQuery :=
  query! Nullable{
    from u in users
    where u["Org"] ==. SqlExpr.param "org"
    select ![u["Id"].as "Id"]}

#guard (prepare% besideNullableQuery).slots == [.named "org"]

#guard ((prepare% besideNullableQuery).statement (.cons none (.cons 7 .nil))).params == #["7"]

/-! A parameter's name has to be a plain identifier that lean-linq gives to no literal. -/

#guard ["org", "_x", "a1", "p", "px1", "P1"].all plainName

#guard ["", ":x", "1a", "a b", "a'b", "a\"", "a:b", "é", "p0", "p12"].all (!plainName ·)

abbrev Odd : Ctx :=
  { tables := [("Users", Users)], params := [(":x", .int), ("p1", .int)] }

-- A name that starts with `:` would read as a cast in the text.
def colonQuery :=
  query! Odd{
    from u in users
    where u["Id"] ==. SqlExpr.param ":x"
    select ![u["Id"].as "Id"]}

#guard
  match Query.prepare? colonQuery with
  | .error (.name ":x") => true
  | _ => false

-- lean-linq's `SqlExpr.param` refuses the name `p1`, and its constructor doesn't. A literal
-- would then share the placeholder `:p1` and take the request's value.
def reservedQuery :=
  Query.from' (ts := Odd) users |>.where'
        (fun u => u["Id"] ==. SqlExprP.widen (SqlExprP.paramE "p1")) |>.where'
      (fun u => u["Id"] >. 18) |>.where'
    fun u => u["Id"] <. 99

#guard
  match Query.prepare? reservedQuery with
  | .error (.name "p1") => true
  | _ => false

-- Two compiled parameters with one placeholder are refused, whatever their names.
#guard
  match wire [("a", .int)] { sql := ":a :a", params := #[(":a", .null), (":a", .int 1)] } with
  | .error (.clash ":a") => true
  | _ => false

#guard repeated? ["a", "b", "a"] == some "a"

#guard repeated? ["a", "b", "c"] == none

-- A placeholder that is no literal and no declared parameter is refused.
#guard
  match wire [("a", .int)] { sql := ":b", params := #[(":b", .null)] } with
  | .error (.unknown ":b") => true
  | _ => false

/-! The first parameter of a name decides whether a slot is bound, as it decides the value. -/

#guard boundIn [("x", .int), ("x", .null .int)] "x"

#guard !boundIn [("x", .null .int), ("x", .int)] "x"

#guard !boundIn [("x", .int)] "y"

/-! A limit and an offset are numbers in the text, with no slot. -/

#guard (prepare% (Query.from' (ts := Plain) users |>.limit 2 |>.offset 1)).slots == []

#guard
  (prepare% (Query.from' (ts := Plain) users |>.limit 2 |>.offset 1)).sql.endsWith
    "LIMIT 2 OFFSET 1"

-- A query that holds a variable can't be prepared while the program builds.
/--
error: Lean's kernel couldn't run `Query.prepare?` on this query while the program builds.
The query has to be a closed term, so it can't use a variable.
-/
#guard_msgs (substring := true) in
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
def everyoneQuery :=
  Query.from' (ts := Plain) users

def everyone :=
  prepared% everyoneQuery

#guard (Eff.eval everyone { clock := 0 }).2.sent.length == 1

/-! `prepared%` keeps the query's names apart from its arguments' names. -/

-- The query's own name is also a parameter's name.
def org :=
  query! Db{
    from u in users
    where u["Org"] ==. SqlExpr.param "org"
    select ![u["Id"].as "Id"]}

def runOrg :=
  prepared% org

#guard ((runOrg (org := 7) (after := "")).eval { clock := 0 }).2.sent.map (·.params) == [#["7"]]

namespace Shadow

/-- A local `Int`, which an argument's type must not pick up. -/
def Int :=
  String

def runShadow :=
  prepared% inOrgQuery

example :=
  runShadow (org := (7 : _root_.Int)) (after := "m")

end Shadow

end QueryPreparedTests
