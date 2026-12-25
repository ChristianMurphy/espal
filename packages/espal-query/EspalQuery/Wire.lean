/-
Copyright (c) 2026 Christian Murphy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Murphy
-/
module

/-!
# Placeholders for Postgres

lean-linq compiles a query to SQL text that names each parameter, as in `:p0` or `:org`. Postgres
reads numbered placeholders, as in `$1`. `placeholders` rewrites one form to the other.

A name inside a quoted string or a quoted identifier is SQL text, and stays as it is. So does the
`::` of a cast. lean-linq's own rewriter, `Driver.rewriteParams`, does the same work as a
`partial def`. This one is total, and `tests/EspalTests/QueryWire.lean` compares the two.

The scan reads the text as UTF-8 bytes, each a `Nat`. Every character it looks for is ASCII, and
no byte of a longer UTF-8 sequence equals an ASCII byte. Lean's kernel evaluates this form quickly,
where turning a `String` into a `List Char` is slow, and `prepare%` relies on that.
-/

@[expose] public section

namespace Espal.Wire

/-- The UTF-8 bytes of `text`. -/
def bytes (text : String) : List Nat :=
  text.toUTF8.data.toList.map (·.toNat)

/-- The characters that UTF-8 `bytes` spell. For the bytes of a `String` it gives the string's
characters back. For bytes that are no UTF-8 it gives some characters and no error, so it is only
for bytes that came from `bytes`. -/
def chars : List Nat → List Char
  | [] => []
  | [a] => if a < 128 then [Char.ofNat a] else []
  | [a, b] =>
    if a < 128 then Char.ofNat a :: chars [b]
    else if a < 224 then [Char.ofNat ((a - 192) * 64 + (b - 128))] else []
  | [a, b, c] =>
    if a < 128 then Char.ofNat a :: chars [b, c]
    else
      if a < 224 then Char.ofNat ((a - 192) * 64 + (b - 128)) :: chars [c]
      else if a < 240 then [Char.ofNat ((a - 224) * 4096 + (b - 128) * 64 + (c - 128))] else []
  | a :: b :: c :: d :: rest =>
    if a < 128 then Char.ofNat a :: chars (b :: c :: d :: rest)
    else
      if a < 224 then Char.ofNat ((a - 192) * 64 + (b - 128)) :: chars (c :: d :: rest)
      else
        if a < 240 then
          Char.ofNat ((a - 224) * 4096 + (b - 128) * 64 + (c - 128)) :: chars (d :: rest)
        else
          Char.ofNat ((a - 240) * 262144 + (b - 128) * 4096 + (c - 128) * 64 + (d - 128)) ::
            chars rest

/-- Where the scan is in the SQL text. -/
inductive Mode where
  /-- Outside any quote. -/
  | plain
  /-- Inside a string or an identifier that the byte `quote` opened. -/
  | quoted (quote : Nat)
  /-- Inside a parameter's name, with `left` bytes of it still to drop. -/
  | name (left : Nat)
  /-- After the first `:` of a cast, so the next byte is copied as it is. -/
  | cast

/-- The entry with the longest placeholder that `text` starts with. So `:p1` never matches the start
of `:p10`. -/
def longest? (entries : List (List Nat × List Nat)) (text : List Nat) :
    Option (List Nat × List Nat) :=
  entries.foldl
    (fun best entry =>
      if entry.1.isPrefixOf text && (best.map (·.1.length)).getD 0 < entry.1.length then some entry
      else best)
    none

/-- The bytes of the SQL text with each placeholder replaced, in reverse. `entries` pairs a
placeholder, such as `:p0`, with its replacement, and the longest placeholder that matches wins.
The bytes 39, 34 and 96 are the quotes `'`, `"` and a backtick, and 58 is `:`. -/
def scan (entries : List (List Nat × List Nat)) : List Nat → Mode → List Nat → List Nat
  | [], _, done => done
  | _ :: rest, .name (left + 1), done => scan entries rest (.name left) done
  | b :: rest, .cast, done => scan entries rest .plain (b :: done)
  | b :: rest, .quoted quote, done =>
    scan entries rest (if b == quote then .plain else .quoted quote) (b :: done)
  | b :: rest, _, done =>
    if b == 39 || b == 34 || b == 96 then scan entries rest (.quoted b) (b :: done)
    else
      if b != 58 then scan entries rest .plain (b :: done)
      else
        if rest.head? == some 58 then scan entries rest .cast (b :: done)
        else
          match longest? entries (b :: rest) with
          | some (placeholder, replacement) =>
            scan entries rest (.name (placeholder.length - 1)) (replacement.reverse ++ done)
          | none => scan entries rest .plain (b :: done)

/-- `sql` with each placeholder outside a quote replaced. `entries` pairs a placeholder, such as
`:p0`, with its replacement, such as `$1`. The longest placeholder that matches wins. A doubled
quote inside a string closes it and opens it again, which leaves the scan inside the string. -/
def placeholders (sql : String) (entries : List (String × String)) : String :=
  String.ofList
    (chars
      (scan (entries.map fun entry => (bytes entry.1, bytes entry.2)) (bytes sql) .plain
          []).reverse)

end Espal.Wire
