module

import Espal
meta import Espal
import LeanLinq.Driver.Wire
meta import LeanLinq.Driver.Wire

/-!
Tests for `Wire.placeholders`, which rewrites lean-linq's named placeholders to Postgres's numbered
ones. Each case also runs lean-linq's own rewriter, `Driver.rewriteParams`, and the two agree.
-/

open Espal

namespace QueryWireTests

/-- Whether Espal's rewriter and lean-linq's give `expected` for `sql`. -/
meta def both (sql : String) (entries : List (String × String)) (expected : String) : Bool :=
  Wire.placeholders sql entries == expected &&
    (LeanLinq.Driver.rewriteParams sql entries).1 == expected

#guard both "" [] ""

#guard both "SELECT 1" [(":p0", "$1")] "SELECT 1"

#guard both "x = :p0" [(":p0", "$1")] "x = $1"

#guard
  both "x = :p0 AND y = :org AND z = :p0" [(":p0", "$1"), (":org", "$2")]
    "x = $1 AND y = $2 AND z = $1"

-- A replacement may be longer than the name, as a cast makes it.
#guard both "(:min < \"a0\".\"Age\")" [(":min", "$1::int4")] "($1::int4 < \"a0\".\"Age\")"

-- The longest name wins, whatever the order of the entries.
#guard both ":p1 :p10 :p1" [(":p1", "$2"), (":p10", "$11")] "$2 $11 $2"

#guard both ":p1 :p10 :p1" [(":p10", "$11"), (":p1", "$2")] "$2 $11 $2"

-- A name inside a string, a quoted identifier or backticks is SQL text.
#guard both "':p0' = :p0" [(":p0", "$1")] "':p0' = $1"

#guard both "\":p0\" = :p0" [(":p0", "$1")] "\":p0\" = $1"

#guard both "`:p0` = :p0" [(":p0", "$1")] "`:p0` = $1"

-- A doubled quote stays inside the string.
#guard both "'it''s :p0' :p0" [(":p0", "$1")] "'it''s :p0' $1"

#guard both "\"a\"\":p0\" :p0" [(":p0", "$1")] "\"a\"\":p0\" $1"

-- The other kind of quote inside a string doesn't end it.
#guard both "'\" :p0' :p0" [(":p0", "$1")] "'\" :p0' $1"

-- A cast isn't a parameter, even when a name follows its second colon.
#guard both "x::p0 = :p0" [(":p0", "$1")] "x::p0 = $1"

-- A name that no entry lists stays.
#guard both "x = :other" [(":p0", "$1")] "x = :other"

#guard both "x = :" [(":p0", "$1")] "x = :"

-- Text outside ASCII passes through, in a string and outside one.
#guard both "'héllo ✓ 😀' = :p0 -- ünïcode" [(":p0", "$1")] "'héllo ✓ 😀' = $1 -- ünïcode"

/-! The bytes and the characters of a text. -/

#guard Wire.bytes "a✓" == [97, 226, 156, 147]

#guard
  ["", "a", "é", "✓", "😀", "aé✓😀z", "😀😀", "é✓"].all fun text =>
    String.ofList (Wire.chars (Wire.bytes text)) == text

/-- Whether `Wire.chars` gives back the characters of `text` from its bytes. -/
def readsBack (text : String) : Bool :=
  Wire.chars (Wire.bytes text) == text.toList

/-- The code points next to each change in UTF-8 length and next to the surrogates. -/
def edges : List Nat :=
  [0, 1, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff]

#guard edges.all fun code => readsBack (String.singleton (Char.ofNat code))

-- Every pair of edges, so each length follows each other length.
#guard
  edges.all fun first =>
    edges.all fun second => readsBack (String.ofList [Char.ofNat first, Char.ofNat second])

-- Every 61st code point, about 18,000 of them, in one text.
#guard readsBack (String.ofList ((List.range 18263).map fun index => Char.ofNat (index * 61)))

end QueryWireTests
