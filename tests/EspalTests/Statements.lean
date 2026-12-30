module

import EspalAuth
import EspalCore
import EspalJson
import EspalQuery
import EspalRoute

/-!
Pins the statement and the axioms of each headline theorem, so a change to either fails the build.
Change a pin only in a commit that says why the statement changed.
-/

/--
info: @Espal.Routable.roundTrip : ∀ {R : Type} [self : Espal.Routable R] (r : R),
  Espal.Routable.ofPath (Espal.Routable.toPath r) = some r
-/
#guard_msgs in
#check @Espal.Routable.roundTrip

/-- info: 'Espal.Routable.roundTrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Espal.Routable.roundTrip

/--
info: Espal.Route.parseNatSeg_natSeg : ∀ (n : Nat), Espal.Route.parseNatSeg (Espal.Route.natSeg n) = some n
-/
#guard_msgs in
#check @Espal.Route.parseNatSeg_natSeg

/-- info: 'Espal.Route.parseNatSeg_natSeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Route.parseNatSeg_natSeg

/--
info: @Espal.Route.natSeg_ne_of_parseNatSeg_none : ∀ {s : String},
  Espal.Route.parseNatSeg s = none → ∀ (n : Nat), Espal.Route.natSeg n ≠ s
-/
#guard_msgs in
#check @Espal.Route.natSeg_ne_of_parseNatSeg_none

/--
info: 'Espal.Route.natSeg_ne_of_parseNatSeg_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Route.natSeg_ne_of_parseNatSeg_none

/--
info: @Espal.Route.matchTable_pathOf : ∀ {α : Type u_1} {routes : List (Routing.Route α)},
  Espal.Route.linksDisjoint routes = true →
    ∀ (i : Fin routes.length) (args : Espal.Route.Args routes[i].segs),
      Espal.Route.Linkable routes[i].segs args →
        Routing.matchTable routes routes[i].method (Espal.Route.pathOf routes[i].segs args) =
          some
            ({ method := routes[i].method, segs := routes[i].segs },
              Espal.Route.applyHandler routes[i].segs routes[i].handler args)
-/
#guard_msgs in
#check @Espal.Route.matchTable_pathOf

/-- info: 'Espal.Route.matchTable_pathOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Route.matchTable_pathOf

/--
info: @Espal.Route.keysDisjoint_map_routeKey : ∀ {α : Type u_1} (routes : List (Routing.Route α)),
  Espal.Route.keysDisjoint (List.map Espal.Route.routeKey routes) = Espal.Route.linksDisjoint routes
-/
#guard_msgs in
#check @Espal.Route.keysDisjoint_map_routeKey

/-- info: 'Espal.Route.keysDisjoint_map_routeKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Route.keysDisjoint_map_routeKey

/--
info: Espal.Route.natAccepts_eq : ∀ (s : String), Espal.Route.natAccepts s = (Routing.Internal.parseNat? s).isSome
-/
#guard_msgs in
#check @Espal.Route.natAccepts_eq

/-- info: 'Espal.Route.natAccepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Route.natAccepts_eq

/--
info: @Espal.Api.matchTable_pathOf : ∀ {α : Type u_1} (t : Espal.Api α) (i : Fin t.routes.length)
  (args : Espal.Route.Args t.routes[i].segs),
  Espal.Route.Linkable t.routes[i].segs args →
    Routing.matchTable t.routes t.routes[i].method (Espal.Route.pathOf t.routes[i].segs args) =
      some
        ({ method := t.routes[i].method, segs := t.routes[i].segs },
          Espal.Route.applyHandler t.routes[i].segs t.routes[i].handler args)
-/
#guard_msgs in
#check @Espal.Api.matchTable_pathOf

/-- info: 'Espal.Api.matchTable_pathOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.matchTable_pathOf

/--
info: @Espal.Route.unshadowed_of_linksDisjoint : ∀ {α : Type u_1} {routes : List (Routing.Route α)},
  Espal.Route.linksDisjoint routes = true → Routing.Internal.unshadowed (List.map Routing.Route.key routes) = true
-/
#guard_msgs in
#check @Espal.Route.unshadowed_of_linksDisjoint

/--
info: 'Espal.Route.unshadowed_of_linksDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Route.unshadowed_of_linksDisjoint

/-- info: 'Espal.Api.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.index

/--
info: @Espal.Route.linksDisjoint_map : ∀ {α : Type u_1} {β : Type u_2} (f : α → β) (routes : List (Routing.Route α)),
  Espal.Route.linksDisjoint (List.map (Espal.Route.mapRoute f) routes) = Espal.Route.linksDisjoint routes
-/
#guard_msgs in
#check @Espal.Route.linksDisjoint_map

/-- info: 'Espal.Route.linksDisjoint_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Route.linksDisjoint_map

/--
info: @Espal.fromJson?_toJson : ∀ {α : Type u_1} [inst : Json.ToJson α] [inst_1 : Json.FromJson α]
  [inst_2 : Json.LawfulJson α] [Espal.TotalJson α] (x : α), Json.fromJson? (Json.toJson x) = Except.ok x
-/
#guard_msgs in
#check @Espal.fromJson?_toJson

/-- info: 'Espal.fromJson?_toJson' does not depend on any axioms -/
#guard_msgs in
#print axioms Espal.fromJson?_toJson

/--
info: @Espal.TotalJson.valid : ∀ {α : Type u_1} {inst : Json.ToJson α} {inst_1 : Json.FromJson α} {inst_2 : Json.LawfulJson α}
  [self : Espal.TotalJson α] (x : α), Json.LawfulJson.Valid x
-/
#guard_msgs in
#check @Espal.TotalJson.valid

/--
info: @Espal.toJson_ne_null : ∀ {α : Type u_1} {inst : Json.ToJson α} [self : Espal.NotNullJson α] (x : α),
  Json.toJson x ≠ Json.null
-/
#guard_msgs in
#check @Espal.NotNullJson.toJson_ne_null

/--
info: @Espal.instTotalJsonOptionOfNotNullJson : ∀ {α : Type u_1} [inst : Json.ToJson α] [inst_1 : Json.FromJson α]
  [inst_2 : Json.LawfulJson α] [Espal.TotalJson α] [Espal.NotNullJson α], Espal.TotalJson (Option α)
-/
#guard_msgs in
#check @Espal.instTotalJsonOptionOfNotNullJson

/-- info: 'Espal.instTotalJsonOptionOfNotNullJson' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.instTotalJsonOptionOfNotNullJson

/--
info: @Espal.instTotalJsonArray : ∀ {α : Type u_1} [inst : Json.ToJson α] [inst_1 : Json.FromJson α]
  [inst_2 : Json.LawfulJson α] [Espal.TotalJson α], Espal.TotalJson (Array α)
-/
#guard_msgs in
#check @Espal.instTotalJsonArray

/-- info: 'Espal.instTotalJsonArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instTotalJsonArray

/--
info: @Espal.instTotalJsonProd : ∀ {α : Type u_1} {β : Type u_2} [inst : Json.ToJson α] [inst_1 : Json.FromJson α]
  [inst_2 : Json.LawfulJson α] [Espal.TotalJson α] [inst_4 : Json.ToJson β] [inst_5 : Json.FromJson β]
  [inst_6 : Json.LawfulJson β] [Espal.TotalJson β], Espal.TotalJson (α × β)
-/
#guard_msgs in
#check @Espal.instTotalJsonProd

/-- info: 'Espal.instTotalJsonProd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.instTotalJsonProd

/--
info: 'Espal.instLawfulJsonInt32_espalJson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.instLawfulJsonInt32_espalJson

/-- info: 'Espal.instTotalJsonInt32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instTotalJsonInt32

/-- info: 'Espal.instLawfulJsonSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instLawfulJsonSmall

/-- info: 'Espal.instTotalJsonSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instTotalJsonSmall

/--
info: @Espal.TotalWire.valid : ∀ {α : Type u_1} {inst : Json.ToJson α} {inst_1 : Json.WireJson α} [self : Espal.TotalWire α]
  (x : α), Json.WireJson.Valid x
-/
#guard_msgs in
#check @Espal.TotalWire.valid

/--
info: @Espal.fromJson?_parse_compress : ∀ {α : Type u_1} [inst : Json.ToJson α] [inst_1 : Json.FromJson α]
  [inst_2 : Json.LawfulJson α] [Espal.TotalJson α] [inst_4 : Json.WireJson α] [Espal.TotalWire α] (x : α),
  Json.Spec.NumbersFit 1000 (Json.toJson x).compress.toList →
    (Json.toJson x).depth ≤ 1024 →
      ∃ j, Json.parse (Json.toJson x).compress = Except.ok j ∧ Json.fromJson? j = Except.ok x
-/
#guard_msgs in
#check @Espal.fromJson?_parse_compress

/--
info: 'Espal.fromJson?_parse_compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.fromJson?_parse_compress

/--
info: @Espal.instTotalWireOption : ∀ {α : Type u_1} [inst : Json.ToJson α] [inst_1 : Json.WireJson α] [Espal.TotalWire α],
  Espal.TotalWire (Option α)
-/
#guard_msgs in
#check @Espal.instTotalWireOption

/--
info: @Espal.instTotalWireArray : ∀ {α : Type u_1} [inst : Json.ToJson α] [inst_1 : Json.WireJson α] [Espal.TotalWire α],
  Espal.TotalWire (Array α)
-/
#guard_msgs in
#check @Espal.instTotalWireArray

/--
info: @Espal.instTotalWireProd : ∀ {α : Type u_1} {β : Type u_2} [inst : Json.ToJson α] [inst_1 : Json.WireJson α]
  [Espal.TotalWire α] [inst_3 : Json.ToJson β] [inst_4 : Json.WireJson β] [Espal.TotalWire β], Espal.TotalWire (α × β)
-/
#guard_msgs in
#check @Espal.instTotalWireProd

/--
info: 'Espal.instWireJsonInt32_espalJson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.instWireJsonInt32_espalJson

/--
info: 'Espal.instWireJsonInt64_espalJson' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.instWireJsonInt64_espalJson

/-- info: 'Espal.instWireJsonSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instWireJsonSmall

/--
info: Espal.decimalInt?_toString : ∀ (i : Int) (maxLength : Nat),
  (toString i).length ≤ maxLength → Espal.decimalInt? (toString i) maxLength = some i
-/
#guard_msgs in
#check @Espal.decimalInt?_toString

/--
info: @Espal.toString_of_decimalInt? : ∀ {s : String} {maxLength : Nat} {i : Int},
  Espal.decimalInt? s maxLength = some i → toString i = s
-/
#guard_msgs in
#check @Espal.toString_of_decimalInt?

/--
info: @Espal.Int64.toJson_of_fromJson? : ∀ {j : Json} {x : Int64}, Json.fromJson? j = Except.ok x → Json.toJson x = j
-/
#guard_msgs in
#check @Espal.Int64.toJson_of_fromJson?

/--
info: 'Espal.Int64.toJson_of_fromJson?' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Int64.toJson_of_fromJson?

/-- info: 'Espal.instLawfulJsonInt64_espalJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instLawfulJsonInt64_espalJson

/-- info: 'Espal.instLawfulJsonUInt64_espalJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instLawfulJsonUInt64_espalJson

/--
info: @Espal.status_of_decodeBody_error : ∀ {α : Type} [inst : Json.FromJson α] {body : ByteArray} {p : Espal.Problem},
  Espal.decodeBody α body = Except.error p →
    p.status = 400 ∧ (Json.parseBytes body).toOption = none ∨
      p.status = 422 ∧
        ∃ j e, Json.parseBytes body = Except.ok j ∧ Json.fromJson? j = Except.error e ∧ p.errors = e.issues
-/
#guard_msgs in
#check @Espal.status_of_decodeBody_error

/--
info: 'Espal.status_of_decodeBody_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.status_of_decodeBody_error

/--
info: @Json.Number.exponent_ofInt_le : ∀ {i : Int} {k : Nat}, i.natAbs < 10 ^ k → (Json.Number.ofInt i).exponent ≤ ↑k
-/
#guard_msgs in
#check @Json.Number.exponent_ofInt_le

/-- info: 'Json.Number.exponent_ofInt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Json.Number.exponent_ofInt_le

/--
info: Espal.Clamp.fromQuery_ok (lo hi : Nat) (h : lo ≤ hi) (s : Option String) : ∃ c, Espal.fromQuery s = Except.ok c
-/
#guard_msgs in
#check Espal.Clamp.fromQuery_ok

/-- info: 'Espal.Clamp.fromQuery_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Clamp.fromQuery_ok

/--
info: Espal.Api.mem_allowed_iff.{u} {α : Type u} (t : Espal.Api α) (path : List String) (m : Std.Http.Method) :
  m ∈ t.allowed path ↔ (t.route? m path).isSome = true
-/
#guard_msgs in
#check Espal.Api.mem_allowed_iff

/-- info: 'Espal.Api.mem_allowed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.mem_allowed_iff

/--
info: Espal.LawfulQuery.fromQuery_toQuery {α : Type} {inst✝ : Espal.ToQuery α} {inst✝¹ : Espal.FromQuery α}
  [self : Espal.LawfulQuery α] (x : α) : Espal.fromQuery (Espal.toQuery x) = Except.ok x
-/
#guard_msgs in
#check Espal.LawfulQuery.fromQuery_toQuery

/-- info: 'Espal.instLawfulQueryNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instLawfulQueryNat

/-- info: 'Espal.instLawfulQueryClamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instLawfulQueryClamp

/-- info: 'Espal.instLawfulQueryOptionOfPresentQuery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Espal.instLawfulQueryOptionOfPresentQuery

/--
info: Espal.Costs.sent_le {α : Type} {x : Espal.Eff α} {n : Nat} (h : Espal.Costs x n) (world : Espal.World) :
  (x.eval world).snd.sent.length ≤ world.sent.length + n
-/
#guard_msgs in
#check Espal.Costs.sent_le

/-- info: 'Espal.Costs.sent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Costs.sent_le

/--
info: Espal.ReadOnly.written_eq {α : Type} {x : Espal.Eff α} (h : Espal.ReadOnly x) (world : Espal.World) :
  (x.eval world).snd.written = world.written
-/
#guard_msgs in
#check Espal.ReadOnly.written_eq

/-- info: 'Espal.ReadOnly.written_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.ReadOnly.written_eq

/--
info: Espal.ReadOnly.committed_eq {α : Type} {x : Espal.Eff α} (h : Espal.ReadOnly x) (world : Espal.World) :
  (x.eval world).snd.committed = world.committed
-/
#guard_msgs in
#check Espal.ReadOnly.committed_eq

/-- info: 'Espal.ReadOnly.committed_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.ReadOnly.committed_eq

/--
info: Espal.costs_atomically (ss : List Espal.Statement) : Espal.Costs (Espal.atomically ss) ss.length
-/
#guard_msgs in
#check Espal.costs_atomically

/-- info: 'Espal.costs_atomically' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.costs_atomically

/--
info: Espal.atomically_ok (ss : List Espal.Statement) (world : Espal.World) (rows : List Espal.Rows)
  (h : ((Espal.atomically ss).eval world).fst = Except.ok rows) :
  rows.length = ss.length ∧ ((Espal.atomically ss).eval world).snd.committed = world.committed ++ ss
-/
#guard_msgs in
#check Espal.atomically_ok

/-- info: 'Espal.atomically_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.atomically_ok

/--
info: Espal.atomically_error (ss : List Espal.Statement) (world : Espal.World) (e : Espal.DbError)
  (h : ((Espal.atomically ss).eval world).fst = Except.error e) :
  ((Espal.atomically ss).eval world).snd.committed = world.committed
-/
#guard_msgs in
#check Espal.atomically_error

/-- info: 'Espal.atomically_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.atomically_error

/--
info: Espal.costs_once (key : Espal.IdempotencyKey) (ss : List Espal.Statement) :
  Espal.Costs (Espal.once key ss) (ss.length + 1)
-/
#guard_msgs in
#check Espal.costs_once

/-- info: 'Espal.costs_once' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.costs_once

/--
info: Espal.keys_nodup {α : Type} {x : Espal.Eff α} (world : Espal.World) (h : world.keys.Nodup) :
  (x.eval world).snd.keys.Nodup
-/
#guard_msgs in
#check Espal.keys_nodup

/-- info: 'Espal.keys_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Espal.keys_nodup

/--
info: Espal.once_repeated (key : Espal.IdempotencyKey) (ss : List Espal.Statement) (world : Espal.World)
  (h : key ∈ world.keys) :
  ((Espal.once key ss).eval world).fst = Except.ok Espal.Once.repeated ∧
    ((Espal.once key ss).eval world).snd.committed = world.committed ∧
      ((Espal.once key ss).eval world).snd.keys = world.keys
-/
#guard_msgs in
#check Espal.once_repeated

/-- info: 'Espal.once_repeated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.once_repeated

/--
info: Espal.once_fresh (key : Espal.IdempotencyKey) (ss : List Espal.Statement) (world : Espal.World) (rows : List Espal.Rows)
  (h : ((Espal.once key ss).eval world).fst = Except.ok (Espal.Once.fresh rows)) :
  ¬key ∈ world.keys ∧
    rows.length = ss.length ∧
      ((Espal.once key ss).eval world).snd.committed = world.committed ++ key.statement :: ss ∧
        ((Espal.once key ss).eval world).snd.keys = world.keys ++ [key]
-/
#guard_msgs in
#check Espal.once_fresh

/-- info: 'Espal.once_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.once_fresh

/--
info: Espal.once_error (key : Espal.IdempotencyKey) (ss : List Espal.Statement) (world : Espal.World) (e : Espal.DbError)
  (h : ((Espal.once key ss).eval world).fst = Except.error e) :
  ((Espal.once key ss).eval world).snd.committed = world.committed ∧
    ((Espal.once key ss).eval world).snd.keys = world.keys
-/
#guard_msgs in
#check Espal.once_error

/-- info: 'Espal.once_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.once_error

/--
info: Espal.Link.toString_local (link : Espal.Link) :
  link.toString.toList.head? = some '/' ∧ link.toString.toList[1]? ≠ some '/' ∧ link.toString.toList[1]? ≠ some '\\'
-/
#guard_msgs in
#check Espal.Link.toString_local

/-- info: 'Espal.Link.toString_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Link.toString_local

/--
info: Espal.Eff.eval_bind {α β : Type} (x : Espal.Eff α) (f : α → Espal.Eff β) (world : Espal.World) :
  (x >>= f).eval world = (f (x.eval world).fst).eval (x.eval world).snd
-/
#guard_msgs in
#check Espal.Eff.eval_bind

/-- info: 'Espal.Eff.eval_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Espal.Eff.eval_bind

/--
info: Espal.Eff.eval_pure {α : Type} (a : α) (world : Espal.World) : (pure a).eval world = (a, world)
-/
#guard_msgs in
#check Espal.Eff.eval_pure

/--
info: Espal.costs_mapM {α β : Type} (f : α → Espal.Eff β) (xs : List α) {j : Nat} (hf : ∀ (a : α), Espal.Costs (f a) j) :
  Espal.Costs (List.mapM f xs) (xs.length * j)
-/
#guard_msgs in
#check Espal.costs_mapM

/-- info: 'Espal.costs_mapM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Espal.costs_mapM

/--
info: Espal.costs_forIn {α σ : Type} (xs : List α) (init : σ) (f : α → σ → Espal.Eff (ForInStep σ)) {j : Nat}
  (hf : ∀ (a : α) (s : σ), Espal.Costs (f a s) j) : Espal.Costs (forIn xs init f) (xs.length * j)
-/
#guard_msgs in
#check Espal.costs_forIn

/-- info: 'Espal.costs_forIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Espal.costs_forIn

/--
info: Espal.IdempotencyKey.ofHeader_eq_ok (scope : String) (values : List String) (key : Espal.IdempotencyKey) :
  Espal.IdempotencyKey.ofHeader scope values = Except.ok key ↔ key.scope = scope ∧ values = [key.key]
-/
#guard_msgs in
#check Espal.IdempotencyKey.ofHeader_eq_ok

/--
info: 'Espal.IdempotencyKey.ofHeader_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.IdempotencyKey.ofHeader_eq_ok

/--
info: Espal.withKey_ok (scope : String) (head : Espal.Head) (next : Espal.IdempotencyKey → Espal.Eff Espal.Reply)
  (key : Espal.IdempotencyKey) (h : Espal.IdempotencyKey.ofHeader scope head.idempotencyKeys = Except.ok key) :
  Espal.withKey scope head next = next key
-/
#guard_msgs in
#check Espal.withKey_ok

/-- info: 'Espal.withKey_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.withKey_ok

/--
info: Espal.withKey_error (scope : String) (head : Espal.Head) (next : Espal.IdempotencyKey → Espal.Eff Espal.Reply)
  (reply : Espal.Reply) (h : Espal.IdempotencyKey.ofHeader scope head.idempotencyKeys = Except.error reply) :
  Espal.withKey scope head next = pure reply
-/
#guard_msgs in
#check Espal.withKey_error

/-- info: 'Espal.withKey_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.withKey_error

/-- info: Espal.ETag.parse?_toString (tag : Espal.ETag) : Espal.ETag.parse? tag.toString = some tag -/
#guard_msgs in
#check Espal.ETag.parse?_toString

/-- info: 'Espal.ETag.parse?_toString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.ETag.parse?_toString

/--
info: Espal.ETag.toString_of_parse? (text : String) (tag : Espal.ETag) (h : Espal.ETag.parse? text = some tag) :
  tag.toString = text
-/
#guard_msgs in
#check Espal.ETag.toString_of_parse?

/-- info: 'Espal.ETag.toString_of_parse?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.ETag.toString_of_parse?

/--
info: Espal.IfMatch.parse?_toString (tag : Espal.ETag) :
  Espal.IfMatch.parse? tag.toString = some (Espal.IfMatch.versions [tag.version])
-/
#guard_msgs in
#check Espal.IfMatch.parse?_toString

/-- info: 'Espal.IfMatch.parse?_toString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.IfMatch.parse?_toString

/--
info: Espal.IfMatch.admits_versions (allowed : List Nat) (version : Nat) :
  (Espal.IfMatch.versions allowed).admits version = allowed.contains version
-/
#guard_msgs in
#check Espal.IfMatch.admits_versions

/-- info: 'Espal.IfMatch.admits_versions' does not depend on any axioms -/
#guard_msgs in
#print axioms Espal.IfMatch.admits_versions

/--
info: Espal.withIfMatch_ok (head : Espal.Head) (next : Espal.IfMatch → Espal.Eff Espal.Reply) (allowed : Espal.IfMatch)
  (h : Espal.IfMatch.ofHeader head.ifMatch = Except.ok allowed) : Espal.withIfMatch head next = next allowed
-/
#guard_msgs in
#check Espal.withIfMatch_ok

/-- info: 'Espal.withIfMatch_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.withIfMatch_ok

/--
info: Espal.withIfMatch_error (head : Espal.Head) (next : Espal.IfMatch → Espal.Eff Espal.Reply) (reply : Espal.Reply)
  (h : Espal.IfMatch.ofHeader head.ifMatch = Except.error reply) : Espal.withIfMatch head next = pure reply
-/
#guard_msgs in
#check Espal.withIfMatch_error

/-- info: 'Espal.withIfMatch_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.withIfMatch_error

/--
info: Espal.Interleaving.committed_unique {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key)
  (s : Espal.Interleaving.State Attempt Key) (h : Espal.Interleaving.Reachable key s) (a b : Attempt)
  (ha : s.phase a = Espal.Interleaving.Phase.committed) (hb : s.phase b = Espal.Interleaving.Phase.committed)
  (same : key a = key b) : a = b
-/
#guard_msgs in
#check Espal.Interleaving.committed_unique

/--
info: 'Espal.Interleaving.committed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Interleaving.committed_unique

/--
info: Espal.Interleaving.repeated_committed {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key)
  (s : Espal.Interleaving.State Attempt Key) (h : Espal.Interleaving.Reachable key s) (a : Attempt)
  (ha : s.phase a = Espal.Interleaving.Phase.repeated) :
  ∃ b, s.phase b = Espal.Interleaving.Phase.committed ∧ key b = key a
-/
#guard_msgs in
#check Espal.Interleaving.repeated_committed

/--
info: 'Espal.Interleaving.repeated_committed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Interleaving.repeated_committed

/--
info: Espal.Interleaving.holder_unique {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key)
  (s : Espal.Interleaving.State Attempt Key) (h : Espal.Interleaving.Reachable key s) (a b : Attempt)
  (ha : s.phase a = Espal.Interleaving.Phase.holding) (hb : s.phase b = Espal.Interleaving.Phase.holding)
  (same : key a = key b) : a = b
-/
#guard_msgs in
#check Espal.Interleaving.holder_unique

/--
info: 'Espal.Interleaving.holder_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Interleaving.holder_unique

/--
info: Espal.Interleaving.key_iff_committed {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key)
  (s : Espal.Interleaving.State Attempt Key) (h : Espal.Interleaving.Reachable key s) (k : Key) :
  s.keys k ↔ ∃ a, s.phase a = Espal.Interleaving.Phase.committed ∧ key a = k
-/
#guard_msgs in
#check Espal.Interleaving.key_iff_committed

/--
info: 'Espal.Interleaving.key_iff_committed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Interleaving.key_iff_committed

section

open Espal.Interleaving

/-- The model isn't empty. Two attempts share a key, the first commits, and the second is then
refused as a repeat. -/
example :
    ∃ s : State Bool Unit,
      Reachable (fun _ => ()) s ∧ s.phase true = .committed ∧ s.phase false = .repeated := by
  have held : Reachable (fun _ : Bool => ()) _ :=
    .step _ _ .init (.hold State.init true (.inl rfl) (by simp [State.init]) (by simp [State.init]))
  have done : Reachable (fun _ : Bool => ()) _ := .step _ _ held (.commit _ true (by simp [move]))
  have refused : Reachable (fun _ : Bool => ()) _ :=
    .step _ _ done (.refuse _ false (.inl (by simp [move, State.init])) (by simp))
  exact ⟨_, refused, by simp [move], by simp [move]⟩

end

/--
info: Espal.Interleaving.linearizable {Attempt : Type} [DecidableEq Attempt] (key : Attempt → Espal.IdempotencyKey)
  (ss : Attempt → List Espal.Statement) (log : List (Attempt × Espal.Interleaving.Finish))
  (s : Espal.Interleaving.State Attempt Espal.IdempotencyKey) (h : Espal.Interleaving.Run key log s) :
  ∃ answers,
    List.map Espal.Interleaving.Finish.ofAnswer
          (Espal.Interleaving.replay key ss (List.map (fun x => x.fst) log) { clock := 0, answers := answers }).fst =
        List.map (fun x => x.snd) log ∧
      ∀ (k : Espal.IdempotencyKey),
        k ∈
            (Espal.Interleaving.replay key ss (List.map (fun x => x.fst) log)
                  { clock := 0, answers := answers }).snd.keys ↔
          s.keys k
-/
#guard_msgs in
#check Espal.Interleaving.linearizable

/--
info: 'Espal.Interleaving.linearizable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Interleaving.linearizable

/--
info: Espal.Interleaving.Run.reachable {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key)
  (log : List (Attempt × Espal.Interleaving.Finish)) (s : Espal.Interleaving.State Attempt Key)
  (h : Espal.Interleaving.Run key log s) : Espal.Interleaving.Reachable key s
-/
#guard_msgs in
#check Espal.Interleaving.Run.reachable

/-- info: 'Espal.Interleaving.Run.reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.Interleaving.Run.reachable

/--
info: Espal.Interleaving.Reachable.run {Attempt Key : Type} [DecidableEq Attempt] (key : Attempt → Key)
  (s : Espal.Interleaving.State Attempt Key) (h : Espal.Interleaving.Reachable key s) :
  ∃ log, Espal.Interleaving.Run key log s
-/
#guard_msgs in
#check Espal.Interleaving.Reachable.run

/--
info: 'Espal.Interleaving.Reachable.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Interleaving.Reachable.run

/--
info: Espal.IfNoneMatch.parse?_toString (tag : Espal.ETag) :
  Espal.IfNoneMatch.parse? tag.toString = some (Espal.IfNoneMatch.versions [tag.version])
-/
#guard_msgs in
#check Espal.IfNoneMatch.parse?_toString

/--
info: 'Espal.IfNoneMatch.parse?_toString' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.IfNoneMatch.parse?_toString

/--
info: Espal.IfNoneMatch.parse?_weak (tag : Espal.ETag) :
  Espal.IfNoneMatch.parse? ("W/" ++ tag.toString) = some (Espal.IfNoneMatch.versions [tag.version])
-/
#guard_msgs in
#check Espal.IfNoneMatch.parse?_weak

/--
info: 'Espal.IfNoneMatch.parse?_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.IfNoneMatch.parse?_weak

/--
info: Espal.Reply.conditional_nil (reply : Espal.Reply) : Espal.Reply.conditional [] reply = reply
-/
#guard_msgs in
#check Espal.Reply.conditional_nil

/--
info: 'Espal.Reply.conditional_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Reply.conditional_nil

/--
info: Espal.Reply.conditional_status (values : List String) (reply : Espal.Reply) (h : reply.status ≠ 200) :
  Espal.Reply.conditional values reply = reply
-/
#guard_msgs in
#check Espal.Reply.conditional_status

/--
info: 'Espal.Reply.conditional_status' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Reply.conditional_status

/--
info: Espal.Reply.conditional_tagged {α : Type} [Espal.ToReply α] (values : List String) (tagged : Espal.Tagged α)
  (seen : Espal.IfNoneMatch) (ok : (Espal.toReply tagged.value).status = 200) (sent : values ≠ [])
  (h : Espal.IfNoneMatch.parse? (", ".intercalate values) = some seen) :
  Espal.Reply.conditional values (Espal.toReply tagged) =
    if seen.matches tagged.tag.version = true then (Espal.toReply tagged).notModified else Espal.toReply tagged
-/
#guard_msgs in
#check Espal.Reply.conditional_tagged

/--
info: 'Espal.Reply.conditional_tagged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Reply.conditional_tagged

/--
info: Espal.Reply.conditional_bad {α : Type} [Espal.ToReply α] (values : List String) (tagged : Espal.Tagged α)
  (ok : (Espal.toReply tagged.value).status = 200) (sent : values ≠ [])
  (h : Espal.IfNoneMatch.parse? (", ".intercalate values) = none) :
  Espal.Reply.conditional values (Espal.toReply tagged) =
    Espal.Reply.badHeader "if-none-match" "The value must be * or a list of entity tags."
-/
#guard_msgs in
#check Espal.Reply.conditional_bad

/--
info: 'Espal.Reply.conditional_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Reply.conditional_bad

/--
info: Espal.IfAbsent.ofHeader_eq_ok (values : List String) (mark : Espal.IfAbsent) :
  Espal.IfAbsent.ofHeader values = Except.ok mark ↔
    values ≠ [] ∧ Espal.IfNoneMatch.parse? (", ".intercalate values) = some Espal.IfNoneMatch.any
-/
#guard_msgs in
#check Espal.IfAbsent.ofHeader_eq_ok

/--
info: 'Espal.IfAbsent.ofHeader_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.IfAbsent.ofHeader_eq_ok

/--
info: Espal.withIfAbsent_ok (head : Espal.Head) (next : Espal.IfAbsent → Espal.Eff Espal.Reply) (mark : Espal.IfAbsent)
  (h : Espal.IfAbsent.ofHeader head.ifNoneMatch = Except.ok mark) : Espal.withIfAbsent head next = next mark
-/
#guard_msgs in
#check Espal.withIfAbsent_ok

/-- info: 'Espal.withIfAbsent_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.withIfAbsent_ok

/--
info: Espal.withIfAbsent_error (head : Espal.Head) (next : Espal.IfAbsent → Espal.Eff Espal.Reply) (reply : Espal.Reply)
  (h : Espal.IfAbsent.ofHeader head.ifNoneMatch = Except.error reply) : Espal.withIfAbsent head next = pure reply
-/
#guard_msgs in
#check Espal.withIfAbsent_error

/-- info: 'Espal.withIfAbsent_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.withIfAbsent_error

/--
info: Espal.Base64Url.decode?_encode (bytes : ByteArray) : Espal.Base64Url.decode? (Espal.Base64Url.encode bytes) = some bytes
-/
#guard_msgs in
#check Espal.Base64Url.decode?_encode

/--
info: 'Espal.Base64Url.decode?_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Base64Url.decode?_encode

/--
info: Espal.Base64Url.encode_of_decode? {text : String} {bytes : ByteArray}
  (decoded : Espal.Base64Url.decode? text = some bytes) : Espal.Base64Url.encode bytes = text
-/
#guard_msgs in
#check Espal.Base64Url.encode_of_decode?

/--
info: 'Espal.Base64Url.encode_of_decode?' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Base64Url.encode_of_decode?

/--
info: Espal.Cursor.verify_sign (keys : List (Espal.Mac.Key Espal.Mac.Kind.cursor)) (key : Espal.Mac.Key Espal.Mac.Kind.cursor)
  (scope : Espal.Cursor.Scope) (expires : UInt64) (position : ByteArray) (seconds : Nat) (listed : key ∈ keys)
  (live : seconds < expires.toNat) :
  Espal.Cursor.verify keys scope seconds (Espal.Cursor.sign key scope expires position) = Except.ok position
-/
#guard_msgs in
#check Espal.Cursor.verify_sign

/-- info: 'Espal.Cursor.verify_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Cursor.verify_sign

/--
info: Espal.Cursor.mac_of_verify {keys : List (Espal.Mac.Key Espal.Mac.Kind.cursor)} {scope : Espal.Cursor.Scope}
  {seconds : Nat} {text : String} {position : ByteArray}
  (accepted : Espal.Cursor.verify keys scope seconds text = Except.ok position) :
  ∃ key, key ∈ keys ∧ ∃ expires, seconds < expires.toNat ∧ text = Espal.Cursor.sign key scope expires position
-/
#guard_msgs in
#check Espal.Cursor.mac_of_verify

/-- info: 'Espal.Cursor.mac_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Cursor.mac_of_verify

/--
info: Espal.Cursor.message_injective (first second : Espal.Cursor.Scope) (early late : UInt64) (a b : ByteArray)
  (same : Espal.Cursor.message first early a = Espal.Cursor.message second late b) :
  first = second ∧ early = late ∧ a = b
-/
#guard_msgs in
#check Espal.Cursor.message_injective

/-- info: 'Espal.Cursor.message_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Cursor.message_injective

/--
info: Espal.Mac.Kind.label_injective (first second : Espal.Mac.Kind) (same : first.label = second.label) : first = second
-/
#guard_msgs in
#check Espal.Mac.Kind.label_injective

/-- info: 'Espal.Mac.Kind.label_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms Espal.Mac.Kind.label_injective

/--
info: Espal.Jwt.verify_sign (rules : Espal.Jwt.Rules) (key : Espal.Mac.Key Espal.Mac.Kind.accessToken)
  (claims : Espal.Jwt.Claims) (seconds : Nat) (listed : key ∈ rules.keys) (live : seconds < claims.expires.toNat) :
  Espal.Jwt.verify rules seconds (Espal.Jwt.sign rules key claims) = Except.ok claims
-/
#guard_msgs in
#check Espal.Jwt.verify_sign

/-- info: 'Espal.Jwt.verify_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Jwt.verify_sign

/--
info: Espal.Jwt.expires_of_verify {rules : Espal.Jwt.Rules} {seconds : Nat} {token : String} {claims : Espal.Jwt.Claims}
  (accepted : Espal.Jwt.verify rules seconds token = Except.ok claims) : seconds < claims.expires.toNat
-/
#guard_msgs in
#check Espal.Jwt.expires_of_verify

/--
info: 'Espal.Jwt.expires_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Jwt.expires_of_verify

/--
info: Espal.Jwt.mac_of_verify {rules : Espal.Jwt.Rules} {seconds : Nat} {token : String} {claims : Espal.Jwt.Claims}
  (accepted : Espal.Jwt.verify rules seconds token = Except.ok claims) :
  ∃ key,
    key ∈ rules.keys ∧
      ∃ payload read,
        token = Espal.Jwt.signPayload key payload ∧
          Espal.Jwt.Payload.read? payload = some read ∧
            read.claims = claims ∧ read.issuer = rules.issuer ∧ rules.audience ∈ read.audiences
-/
#guard_msgs in
#check Espal.Jwt.mac_of_verify

/-- info: 'Espal.Jwt.mac_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Jwt.mac_of_verify

/--
info: Espal.Guarded.admit_open (authenticate : Espal.Authenticate) (head : Espal.Head) (endpoint : Espal.Endpoint) :
  (Espal.Guarded.open endpoint).admit authenticate head = pure (Except.ok none)
-/
#guard_msgs in
#check Espal.Guarded.admit_open

/-- info: 'Espal.Guarded.admit_open' does not depend on any axioms -/
#guard_msgs in
#print axioms Espal.Guarded.admit_open

/--
info: Espal.Guarded.endpoint_open (endpoint : Espal.Endpoint) (identity : Option Espal.Identity) :
  (Espal.Guarded.open endpoint).endpoint identity = endpoint
-/
#guard_msgs in
#check Espal.Guarded.endpoint_open

/-- info: 'Espal.Guarded.endpoint_open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.Guarded.endpoint_open

/--
info: Espal.Guarded.admit_refused (authenticate : Espal.Authenticate) (head : Espal.Head)
  (route : Espal.Member → Espal.Endpoint) (world after : Espal.World)
  (refused : (authenticate head).eval world = (none, after)) :
  ((Espal.Guarded.member route).admit authenticate head).eval world = (Except.error Espal.Reply.unauthorized, after)
-/
#guard_msgs in
#check Espal.Guarded.admit_refused

/-- info: 'Espal.Guarded.admit_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.Guarded.admit_refused

/--
info: Espal.Guarded.admit_member (authenticate : Espal.Authenticate) (head : Espal.Head)
  (route : Espal.Member → Espal.Endpoint) (world after : Espal.World) (identity : Espal.Identity)
  (accepted : (authenticate head).eval world = (some identity, after)) :
  ((Espal.Guarded.member route).admit authenticate head).eval world = (Except.ok (some identity), after) ∧
    ∃ member,
      member.tenant = identity.tenant ∧
        member.subject = identity.subject ∧ (Espal.Guarded.member route).endpoint (some identity) = route member
-/
#guard_msgs in
#check Espal.Guarded.admit_member

/-- info: 'Espal.Guarded.admit_member' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Espal.Guarded.admit_member

/--
info: Espal.Jwt.identity_of_authenticate (rules : Espal.Jwt.Rules) (head : Espal.Head) (world after : Espal.World)
  (identity : Espal.Identity) (accepted : (Espal.Jwt.authenticate rules head).eval world = (some identity, after)) :
  ∃ token claims,
    head.bearer? = some token ∧
      Espal.Jwt.verify rules (world.clock / 1000) token = Except.ok claims ∧
        identity = { tenant := claims.tenant, subject := claims.subject }
-/
#guard_msgs in
#check Espal.Jwt.identity_of_authenticate

/--
info: 'Espal.Jwt.identity_of_authenticate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Jwt.identity_of_authenticate

/--
info: Espal.PageSize.fromQuery_ok (text : Option String) : ∃ size, Espal.fromQuery text = Except.ok size
-/
#guard_msgs in
#check Espal.PageSize.fromQuery_ok

/--
info: 'Espal.PageSize.fromQuery_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.PageSize.fromQuery_ok

/--
info: Espal.PageSize.fromQuery_none : Espal.fromQuery none = Except.ok Espal.PageSize.default
-/
#guard_msgs in
#check Espal.PageSize.fromQuery_none

/--
info: 'Espal.PageSize.fromQuery_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.PageSize.fromQuery_none

/--
info: @Espal.Page.toReply_link : ∀ {α : Type} [inst : Espal.ToReply (List α)] (items : List α) (next : Espal.Link),
  (Espal.toReply { items := items, next := some next }).headers =
    ("link", "<" ++ toString next ++ ">; rel=\"next\"") :: (Espal.toReply items).headers
-/
#guard_msgs in
#check @Espal.Page.toReply_link

/-- info: 'Espal.Page.toReply_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Page.toReply_link

/--
info: @Espal.Page.toReply_last : ∀ {α : Type} [inst : Espal.ToReply (List α)] (items : List α),
  Espal.toReply { items := items, next := none } = Espal.toReply items
-/
#guard_msgs in
#check @Espal.Page.toReply_last

/-- info: 'Espal.Page.toReply_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Page.toReply_last

/--
info: Espal.Link.toString_plain (link : Espal.Link) (c : Char) : c ∈ link.toString.toList → c ≠ '>' ∧ c ≠ '\x0d' ∧ c ≠ '\n'
-/
#guard_msgs in
#check Espal.Link.toString_plain

/-- info: 'Espal.Link.toString_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Link.toString_plain

/--
info: @Espal.Paging.scope_next : ∀ {π : Type} [inst : Espal.Position π] (pager : Espal.Pager) (tenant : Option Espal.Tenant)
  (path : List String) (query : Espal.Query) (expires : UInt64) (position : π),
  Espal.Paging.scope tenant path
      (Espal.Paging.next pager (Espal.Paging.scope tenant path query) expires path query position).query =
    Espal.Paging.scope tenant path query
-/
#guard_msgs in
#check @Espal.Paging.scope_next

/-- info: 'Espal.Paging.scope_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Paging.scope_next

/--
info: @Espal.Paging.after?_next : ∀ {π : Type} [inst : Espal.Position π] (pager : Espal.Pager),
  pager.Lawful →
    ∀ (tenant : Option Espal.Tenant) (path : List String) (query : Espal.Query) (expires : UInt64) (seconds : Nat)
      (position : π),
      seconds < expires.toNat →
        ∃ after,
          Espal.Paging.after? pager (Espal.Paging.scope tenant path query) seconds
                (Espal.Paging.next pager (Espal.Paging.scope tenant path query) expires path query position).query =
              Except.ok after ∧
            after.position? = some position
-/
#guard_msgs in
#check @Espal.Paging.after?_next

/-- info: 'Espal.Paging.after?_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Paging.after?_next

/--
info: @Espal.Paging.verified_of_after? : ∀ {π : Type} [inst : Espal.Position π] (pager : Espal.Pager)
  (scope : Espal.Cursor.Scope) (seconds : Nat) (query : Espal.Query) (position : π) (after : Espal.After π),
  Espal.Paging.after? pager scope seconds query = Except.ok after →
    after.position? = some position →
      ∃ text bytes,
        List.map (fun x => x.snd) (List.filter (fun x => x.fst == "cursor") query) = [text] ∧
          pager.verify scope seconds text = Except.ok bytes ∧ Espal.Position.read? bytes = some position
-/
#guard_msgs in
#check @Espal.Paging.verified_of_after?

/--
info: 'Espal.Paging.verified_of_after?' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Paging.verified_of_after?

/--
info: Espal.Pager.ofKeys_lawful (keys : List (Espal.Mac.Key Espal.Mac.Kind.cursor)) (nonempty : keys ≠ []) :
  (Espal.Pager.ofKeys keys).Lawful
-/
#guard_msgs in
#check Espal.Pager.ofKeys_lawful

/-- info: 'Espal.Pager.ofKeys_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Pager.ofKeys_lawful

/--
info: @Espal.Prepared.statement_sql : ∀ {params : List (String × LeanLinq.SqlType)} {s : LeanLinq.Schema}
  (p : Espal.Prepared params s) (env env' : LeanLinq.ParamEnv params), (p.statement env).sql = (p.statement env').sql
-/
#guard_msgs in
#check @Espal.Prepared.statement_sql

/--
info: 'Espal.Prepared.statement_sql' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Prepared.statement_sql

/--
info: @Espal.Query.prepare?_prepared : ∀ {c : LeanLinq.Ctx} {s : LeanLinq.Schema} (q : LeanLinq.Query c s)
  (ok : (Espal.Query.prepare? q).toOption.isSome = true), Espal.Query.prepare? q = Except.ok (Espal.Query.prepared q ok)
-/
#guard_msgs in
#check @Espal.Query.prepare?_prepared

/--
info: 'Espal.Query.prepare?_prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Query.prepare?_prepared

/--
info: @Espal.paramText?_isSome : ∀ {params : List (String × LeanLinq.SqlType)} (env : LeanLinq.ParamEnv params)
  (name : String), Espal.boundIn params name = true → (Espal.paramText? env name).isSome = true
-/
#guard_msgs in
#check @Espal.paramText?_isSome

/-- info: 'Espal.paramText?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.paramText?_isSome

/--
info: @Espal.Prepared.slot_filled : ∀ {params : List (String × LeanLinq.SqlType)} {s : LeanLinq.Schema}
  (p : Espal.Prepared params s) (env : LeanLinq.ParamEnv params) (name : String),
  Espal.Slot.named name ∈ p.slots → (Espal.paramText? env name).isSome = true
-/
#guard_msgs in
#check @Espal.Prepared.slot_filled

/--
info: 'Espal.Prepared.slot_filled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Espal.Prepared.slot_filled

/--
info: Espal.Api.match?_slashed.{u} {α : Type u} (t : Espal.Api α) (method : Std.Http.Method) (path : List String)
  (h : Espal.slashed path = true) : t.match? method path = none
-/
#guard_msgs in
#check Espal.Api.match?_slashed

/-- info: 'Espal.Api.match?_slashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.match?_slashed

/--
info: Espal.Api.allowed_slashed.{u} {α : Type u} (t : Espal.Api α) (path : List String) (h : Espal.slashed path = true) :
  t.allowed path = []
-/
#guard_msgs in
#check Espal.Api.allowed_slashed

/-- info: 'Espal.Api.allowed_slashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.allowed_slashed

/--
info: @Espal.Api.match?_pathOf : ∀ {α : Type u_1} (t : Espal.Api α) (i : Fin t.routes.length)
  (args : Espal.Route.Args t.routes[i].segs),
  Espal.Route.Linkable t.routes[i].segs args →
    Espal.slashed (Espal.Route.pathOf t.routes[i].segs args) = false →
      t.match? t.routes[i].method (Espal.Route.pathOf t.routes[i].segs args) =
        some
          ({ method := t.routes[i].method, segs := t.routes[i].segs },
            Espal.Route.applyHandler t.routes[i].segs t.routes[i].handler args)
-/
#guard_msgs in
#check @Espal.Api.match?_pathOf

/-- info: 'Espal.Api.match?_pathOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.match?_pathOf

/--
info: Espal.Api.route?_head.{u} {α : Type u} (t : Espal.Api α) (path : List String)
  (h : t.match? Std.Http.Method.head path = none) :
  t.route? Std.Http.Method.head path = t.match? Std.Http.Method.get path
-/
#guard_msgs in
#check Espal.Api.route?_head

/-- info: 'Espal.Api.route?_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.route?_head

/--
info: Espal.Api.route?_of_ne_head.{u} {α : Type u} (t : Espal.Api α) (method : Std.Http.Method) (path : List String)
  (h : method ≠ Std.Http.Method.head) : t.route? method path = t.match? method path
-/
#guard_msgs in
#check Espal.Api.route?_of_ne_head

/-- info: 'Espal.Api.route?_of_ne_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.route?_of_ne_head

/--
info: Espal.Api.reply?_head (t : Espal.Api Espal.Guarded) (path : List String) (query : Espal.Query) (head : Espal.Head)
  (body : ByteArray) (world : Espal.World) (identity : Option Espal.Identity) (pager : Option Espal.Pager)
  (h : t.match? Std.Http.Method.head path = none) :
  t.reply? Std.Http.Method.head path query head body world identity pager =
    Option.map Espal.Reply.withoutBody (t.reply? Std.Http.Method.get path query head body world identity pager)
-/
#guard_msgs in
#check Espal.Api.reply?_head

/-- info: 'Espal.Api.reply?_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Espal.Api.reply?_head
