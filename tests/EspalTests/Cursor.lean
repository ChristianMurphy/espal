module

import Espal
meta import Espal

/-!
Tests for the parts of `Cursor` that need no MAC, which are the bytes a MAC covers. OpenSSL
computes the MAC in compiled C, so `lake exe auth-test` checks `Cursor.sign` and `Cursor.verify`.
-/

open Espal

namespace CursorTests

/-- The tenant that `id` names. -/
meta def tenant (id : String) : Option Tenant :=
  Tenant.ofString? id

/-! A frame ends in `0`, and writes a `0` or a `1` inside as two bytes. -/

#guard Cursor.frame [] == [0]

#guard Cursor.frame [97, 98] == [97, 98, 0]

#guard Cursor.frame [0] == [1, 1, 0]

#guard Cursor.frame [1] == [1, 2, 0]

#guard Cursor.frame [0, 1, 2, 255] == [1, 1, 1, 2, 2, 255, 0]

-- Two lists that a plain end mark would confuse.
#guard Cursor.frame [1, 1] != Cursor.frame [0]

#guard Cursor.frame [97] ++ Cursor.frame [] != Cursor.frame [] ++ Cursor.frame [97]

/-! A scope's bytes, which Python's reference in `AuthTest.lean` writes the same way. -/

#guard
  (Cursor.Scope.mk (tenant "acme") ["a"] [("x", "y")]).bytes ==
    [1, 97, 99, 109, 101, 0, 1, 97, 0, 0, 1, 120, 0, 121, 0, 0]

#guard (Cursor.Scope.mk none [] []).bytes == [0, 0, 0]

/-- Whether two scopes give different bytes. -/
meta def apart (first second : Cursor.Scope) : Bool :=
  first.bytes != second.bytes

-- No tenant and a collection that starts with the tenant's name.
#guard apart ⟨tenant "acme", ["a"], []⟩ ⟨none, ["acme", "a"], []⟩

-- One segment that holds a `/`, and two segments.
#guard apart ⟨none, ["a/b"], []⟩ ⟨none, ["a", "b"], []⟩

#guard apart ⟨none, ["a", ""], []⟩ ⟨none, ["a"], []⟩

-- A segment moved into a filter.
#guard apart ⟨none, ["a", "b"], [("c", "d")]⟩ ⟨none, ["a"], [("b", "c"), ("d", "")]⟩

-- A byte moved between a filter's name and its value, and between two filters.
#guard apart ⟨none, ["a"], [("ab", "c")]⟩ ⟨none, ["a"], [("a", "bc")]⟩

#guard apart ⟨none, ["a"], [("a", "b"), ("c", "d")]⟩ ⟨none, ["a"], [("a", "bc"), ("", "d")]⟩

#guard apart ⟨none, ["a"], [("a", "b")]⟩ ⟨none, ["a"], [("a", "b"), ("", "")]⟩

#guard apart ⟨none, ["a"], [("a", "b"), ("c", "d")]⟩ ⟨none, ["a"], [("c", "d"), ("a", "b")]⟩

-- A filter that holds the bytes of an end mark and of a filter's start.
#guard apart ⟨none, ["a"], [("a", "b\x00\x01c")]⟩ ⟨none, ["a"], [("a", "b"), ("c", "")]⟩

/-! The expiry is eight bytes, the highest first. -/

#guard Cursor.expiryBytes 0 == [0, 0, 0, 0, 0, 0, 0, 0]

#guard Cursor.expiryBytes 4102444800 == [0, 0, 0, 0, 244, 134, 87, 0]

#guard Cursor.expiryBytes 18446744073709551615 == [255, 255, 255, 255, 255, 255, 255, 255]

#guard Cursor.expiryOf [0, 0, 0, 0, 244, 134, 87, 0] == 4102444800

#guard Cursor.expiryOf [1, 0, 0, 0, 0, 0, 0, 0] == 72057594037927936

-- The message is the scope, the expiry and the position, and the payload leaves the scope out.
#guard
  (Cursor.message ⟨none, ["a"], []⟩ 258 ⟨#[7, 0]⟩).data ==
    #[0, 1, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 7, 0]

#guard (Cursor.payload 258 ⟨#[7, 0]⟩).data == #[0, 0, 0, 0, 0, 0, 1, 2, 7, 0]

/-! A cursor takes a cursor key, and no other kind. -/

/--
error: Application type mismatch: The argument
  key
has type
  Mac.Key Mac.Kind.accessToken
but is expected to have type
  Mac.Key Mac.Kind.cursor
in the application
  Cursor.sign key
-/
#guard_msgs in
example (key : Mac.Key .accessToken) (scope : Cursor.Scope) : String :=
  Cursor.sign key scope 0 .empty

/--
error: Application type mismatch: The argument
  keys
has type
  List (Mac.Key Mac.Kind.session)
but is expected to have type
  List (Mac.Key Mac.Kind.cursor)
in the application
  Cursor.verify keys
-/
#guard_msgs in
example (keys : List (Mac.Key .session)) (scope : Cursor.Scope) (text : String) :
    Except Cursor.Refusal ByteArray :=
  Cursor.verify keys scope 0 text

end CursorTests
