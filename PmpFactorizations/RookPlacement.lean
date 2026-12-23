import PmpFactorizations.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The Index-2 Rook-Placement Factorization Theorem

This module proves our core algebraic theorem (`index2_rook_factorization`):
Let `p` be a prime, `T ≤ GL(2, ZMod p)`, and `S ≤ T` an index-2 subgroup with
representative `t ∈ T \ S`. Suppose `e₀, e₁ ∈ (ZMod p)²` form a basis such that
`e₀` avoids the `S`-orbit of `H = ZMod p · e₁` and `e₁` avoids the `S·t`-orbit
of `H` (under inverse action `y⁻¹ • H`).

For any `v' ∈ (ZMod p)²`, expand `r⁻¹ • v' = a(r) • e₀ + b(r) • e₁` and define
the signed coordinate map:
* `Φ(r) = (-a(r),  b(r))` if `r ∈ S`,
* `Φ(r) = ( a(r), -b(r))` if `r ∈ S · t`.

If there exists a bijection `σ : ZMod p ≃ ZMod p` whose graph `{(x, σ x)}` is
contained in `Φ(T)` (a `$p$-rook placement`), then `Aff2 p T` admits an explicit
exact `(p, |T|, p)`-factorization `H · B · C` with `H = lineSubgroup e₁` of order `p`,
`B = S · {(0, 1), (t • v', t)}`, and `|C| = p`.
-/

namespace PmpFactorizations

section RookPlacement

variable {p : ℕ} [Fact p.Prime] {T : Subgroup (GL2 p)} [Fintype T]

/-- Linear independence of `e₀, e₁ : Fin 2 → ZMod p`: every vector has unique
coordinates `(a, b)` with `v = a • e₀ + b • e₁`, packaged via `coord₀, coord₁`. -/
structure Basis2 (p : ℕ) where
  e₀ : Fin 2 → ZMod p
  e₁ : Fin 2 → ZMod p
  coord₀ : (Fin 2 → ZMod p) → ZMod p
  coord₁ : (Fin 2 → ZMod p) → ZMod p
  decomp : ∀ v, coord₀ v • e₀ + coord₁ v • e₁ = v
  unique : ∀ a b : ZMod p, a • e₀ + b • e₁ = 0 → a = 0 ∧ b = 0

lemma Basis2.e₁_ne_zero (B2 : Basis2 p) : B2.e₁ ≠ 0 := by
  intro h
  have := B2.unique 0 1 (by simp [h])
  exact one_ne_zero this.2

/-- A vector `w` is complementary to `y⁻¹ • (ZMod p · e₁)` if `y • w` is not a
scalar multiple of `e₁`. When `y • w` is not in the line `e₁`, the map
`(c, k) ↦ c • e₁ + k • (y • w)` is a bijection `(ZMod p)² → (Fin 2 → ZMod p)`. -/
lemma line_transversal_bijective {e₁ u : Fin 2 → ZMod p}
    (he₁ : e₁ ≠ 0) (hu : ∀ c : ZMod p, u ≠ c • e₁) :
    Function.Bijective (fun ck : ZMod p × ZMod p => ck.1 • e₁ + ck.2 • u) := by
  -- Since `ZMod p × ZMod p` and `Fin 2 → ZMod p` both have cardinality `p²`,
  -- injectivity suffices!
  have hcard : Fintype.card (ZMod p × ZMod p) = Fintype.card (Fin 2 → ZMod p) := by
    simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, sq]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  rintro ⟨c1, k1⟩ ⟨c2, k2⟩ h
  have hsub : (c1 - c2) • e₁ + (k1 - k2) • u = 0 := by
    have h1 : (c1 • e₁ + k1 • u) - (c2 • e₁ + k2 • u) = 0 := sub_eq_zero.mpr h
    simpa [sub_smul, add_sub_add_comm] using h1
  by_cases hk : k1 - k2 = 0
  · have hk' : k1 = k2 := sub_eq_zero.mp hk
    rw [hk, zero_smul, add_zero] at hsub
    have hc : c1 - c2 = 0 := by
      by_contra hcn
      have : e₁ = 0 := by
        have hinv := congrArg (fun z => (c1 - c2)⁻¹ • z) hsub
        simpa [smul_smul, inv_mul_cancel₀ hcn] using hinv
      exact he₁ this
    exact Prod.ext (sub_eq_zero.mp hc) hk'
  · exfalso
    have hu_eq : u = (-(k1 - k2)⁻¹ * (c1 - c2)) • e₁ := by
      have h1 : (k1 - k2) • u = (-(c1 - c2)) • e₁ := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsub
      have h2 := congrArg (fun z => (k1 - k2)⁻¹ • z) h1
      simpa [smul_smul, inv_mul_cancel₀ hk, neg_mul] using h2
    exact hu _ hu_eq

/-- **Index-2 Subgroup Data** for `T ≤ GL(2, ZMod p)`:
an index-2 subgroup `S ≤ T` with coset representative `t ∈ T \ S`, such that
`e₀` avoids the `S`-orbit of `e₁` and `e₁` avoids the `S·t`-orbit of `e₁`. -/
structure Index2Data (p : ℕ) (T : Subgroup (GL2 p)) where
  S : Subgroup T
  [decS : DecidablePred (· ∈ S)]
  t : T
  ht_not_mem : t ∉ S
  hindex2 : ∀ r : T, r ∈ S ∨ r * t⁻¹ ∈ S
  hS_normal : ∀ s : T, s ∈ S → t * s * t⁻¹ ∈ S
  B2 : Basis2 p
  he₀_avoids_S : ∀ s : T, s ∈ S → ∀ c : ZMod p, Aff2.act s B2.e₀ ≠ c • B2.e₁
  he₁_avoids_St : ∀ s : T, s ∈ S → ∀ c : ZMod p, Aff2.act (s * t) B2.e₁ ≠ c • B2.e₁

attribute [instance] Index2Data.decS

namespace Index2Data

variable (D : Index2Data p T)

lemma mul_t_not_mem {s : T} (hs : s ∈ D.S) : s * D.t ∉ D.S := by
  intro hst
  have : D.t = s⁻¹ * (s * D.t) := by group
  rw [this] at D.ht_not_mem
  exact D.ht_not_mem (D.S.mul_mem (D.S.inv_mem hs) hst)

lemma not_mem_mul_not_mem {r1 r2 : T} (h1 : r1 ∉ D.S) (h2 : r2 ∉ D.S) : r1 * r2 ∈ D.S := by
  have hr1 : r1 * D.t⁻¹ ∈ D.S := (D.hindex2 r1).resolve_left h1
  have hr2 : r2 * D.t⁻¹ ∈ D.S := (D.hindex2 r2).resolve_left h2
  -- Note `t * (r2 * t⁻¹) * t⁻¹ ∈ S`, Wait: we need `t² ∈ S` first!
  -- Wait: since `t ∉ S`, `(t⁻¹) ∉ S`, so `t⁻¹ * t⁻¹`? Better: `t * t ∈ S` iff `t⁻¹ ∉ S`!
  -- Actually from `hindex2 t⁻¹`: either `t⁻¹ ∈ S` (impossible since `t ∉ S`) or `t⁻¹ * t⁻¹ ∈ S`!
  have htinv_not : D.t⁻¹ ∉ D.S := fun h => D.ht_not_mem (by simpa using D.S.inv_mem h)
  have ht2inv : D.t⁻¹ * D.t⁻¹ ∈ D.S := (D.hindex2 D.t⁻¹).resolve_left htinv_not
  have ht2 : D.t * D.t ∈ D.S := by
    have : D.t * D.t = (D.t⁻¹ * D.t⁻¹)⁻¹ := by group
    rw [this]; exact D.S.inv_mem ht2inv
  have hconj : D.t * (r2 * D.t⁻¹) * D.t⁻¹ ∈ D.S := D.hS_normal _ hr2
  have hrew : r1 * r2 = (r1 * D.t⁻¹) * (D.t * (r2 * D.t⁻¹) * D.t⁻¹) * (D.t * D.t) := by group
  rw [hrew]
  exact D.S.mul_mem (D.S.mul_mem hr1 hconj) ht2

lemma mem_mul_not_mem {s r : T} (hs : s ∈ D.S) (hr : r ∉ D.S) : s * r ∉ D.S := by
  intro hsr
  have : r = s⁻¹ * (s * r) := by group
  rw [this] at hr
  exact hr (D.S.mul_mem (D.S.inv_mem hs) hsr)

lemma not_mem_mul_mem {r s : T} (hr : r ∉ D.S) (hs : s ∈ D.S) : r * s ∉ D.S := by
  intro hrs
  have : r = (r * s) * s⁻¹ := by group
  rw [this] at hr
  exact hr (D.S.mul_mem hrs (D.S.inv_mem hs))

lemma inv_not_mem {r : T} (hr : r ∉ D.S) : r⁻¹ ∉ D.S :=
  fun h => hr (by simpa using D.S.inv_mem h)

/-- Signed coordinate map `Φ(v', r) ∈ (ZMod p) × (ZMod p)`:
`(-a(r), b(r))` for `r ∈ S`, and `(a(r), -b(r))` for `r ∉ S`,
where `r⁻¹ • v' = a(r) • e₀ + b(r) • e₁`. -/
def phi (v' : Fin 2 → ZMod p) (r : T) : ZMod p × ZMod p :=
  let u := Aff2.act r⁻¹ v'
  let a := D.B2.coord₀ u
  let b := D.B2.coord₁ u
  if r ∈ D.S then (-a, b) else (a, -b)

/-- **THE INDEX-2 ROOK-PLACEMENT FACTORIZATION THEOREM**:
Given `Index2Data D`, a vector `v' : Fin 2 → ZMod p`, a permutation
`σ : ZMod p ≃ ZMod p`, and a witness map `rOf : ZMod p → T` such that
`D.phi v' (rOf x) = (x, σ x)` for every `x : ZMod p`,
there exist explicit subsets `B, C ⊆ Aff2 p T` with `|B| = |T|`, `|C| = p`,
and an exact factorization `Aff2 p T = H · B · C` where `H = lineSubgroup D.B2.e₁`. -/
theorem index2_rook_factorization
    (v' : Fin 2 → ZMod p)
    (σ : ZMod p ≃ ZMod p)
    (rOf : ZMod p → T)
    (hrook : ∀ x : ZMod p, D.phi v' (rOf x) = (x, σ x)) :
    ∃ (A B C : Finset (Aff2 p T)),
      (∀ g, g ∈ A ↔ g ∈ Aff2.lineSubgroup (T := T) D.B2.e₁) ∧
      A.card = p ∧ B.card = Fintype.card T ∧ C.card = p ∧
      ExactFactorization3 (Aff2 p T) A B C := by
  classical
  -- Construct `A = H`, `B = S · {(0, 1), (t • v', t)}`, and `C = {(r_x • w_x, r_x) : x ∈ ZMod p}`!
  let A : Finset (Aff2 p T) :=
    Finset.univ.image (fun c : ZMod p => (⟨c • D.B2.e₁, 1⟩ : Aff2 p T))
  let Sfin : Finset T := Finset.univ.filter (fun s : T => s ∈ D.S)
  let B0 : Finset (Aff2 p T) := Sfin.image (fun s : T => (⟨0, s⟩ : Aff2 p T))
  let B1 : Finset (Aff2 p T) :=
    Sfin.image (fun s : T => (⟨Aff2.act (s * D.t) v', s * D.t⟩ : Aff2 p T))
  let B : Finset (Aff2 p T) := B0 ∪ B1
  -- Define `wOf x`: if `rOf x ∈ S`, `-a(r_x) • e₀ = x • e₀`; if `rOf x ∉ S`, `-b(r_x) • e₁ = σ(x) • e₁`!
  let wOf : ZMod p → (Fin 2 → ZMod p) := fun x =>
    if rOf x ∈ D.S then x • D.B2.e₀ else (σ x) • D.B2.e₁
  let cOf : ZMod p → Aff2 p T := fun x => ⟨Aff2.act (rOf x) (wOf x), rOf x⟩
  let C : Finset (Aff2 p T) := Finset.univ.image cOf
  -- Key identities from `hrook x`:
  have hphi_S : ∀ x, rOf x ∈ D.S →
      wOf x = x • D.B2.e₀ ∧
      wOf x + Aff2.act (rOf x)⁻¹ v' = (σ x) • D.B2.e₁ := by
    intro x hS
    have hp := hrook x
    simp only [phi, if_pos hS, Prod.mk.injEq] at hp
    have hw : wOf x = x • D.B2.e₀ := if_pos hS
    refine ⟨hw, ?_⟩
    have hdec := D.B2.decomp (Aff2.act (rOf x)⁻¹ v')
    rw [hw, ← hdec, ← hp.1, ← hp.2]
    simp [neg_smul, add_assoc]
  have hphi_notS : ∀ x, rOf x ∉ D.S →
      wOf x = (σ x) • D.B2.e₁ ∧
      wOf x + Aff2.act (rOf x)⁻¹ v' = x • D.B2.e₀ := by
    intro x hnS
    have hp := hrook x
    simp only [phi, if_neg hnS, Prod.mk.injEq] at hp
    have hw : wOf x = (σ x) • D.B2.e₁ := if_neg hnS
    refine ⟨hw, ?_⟩
    have hdec := D.B2.decomp (Aff2.act (rOf x)⁻¹ v')
    rw [hw, ← hdec, ← hp.1, ← hp.2]
    simp [neg_smul]
    abel
  -- Note `rOf` is injective (since `D.phi v' (rOf x) = (x, σ x)` has first coord `x`)!
  have hrOf_inj : Function.Injective rOf := fun x1 x2 h => by
    have h1 := congrArg (fun r => (D.phi v' r).1) h
    simpa [hrook] using h1
  have hcOf_inj : Function.Injective cOf := fun x1 x2 h =>
    hrOf_inj (congrArg Aff2.lin h)
  -- Cardinalities of `A`, `B`, `C`:
  have hA_mem : ∀ g : Aff2 p T, g ∈ A ↔ g ∈ Aff2.lineSubgroup (T := T) D.B2.e₁ := by
    intro g
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Aff2.lineSubgroup,
      Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  have hA_card : A.card = p := by
    have hinj : Function.Injective (fun c : ZMod p => (⟨c • D.B2.e₁, 1⟩ : Aff2 p T)) := by
      intro c1 c2 h
      have hv : c1 • D.B2.e₁ = c2 • D.B2.e₁ := congrArg Aff2.vec h
      have h0 : (c1 - c2) • D.B2.e₁ = 0 := by rw [sub_smul, hv, sub_self]
      have := D.B2.unique 0 (c1 - c2) (by simpa using h0)
      exact sub_eq_zero.mp this.2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hC_card : C.card = p := by
    rw [Finset.card_image_of_injective _ hcOf_inj, Finset.card_univ, ZMod.card]
  have hB_disj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro b hb0 hb1
    rcases Finset.mem_image.mp hb0 with ⟨s0, hs0, rfl⟩
    rcases Finset.mem_image.mp hb1 with ⟨s1, hs1, heq⟩
    have hlin : s1 * D.t = s0 := congrArg Aff2.lin heq
    have hs0' : s0 ∈ D.S := (Finset.mem_filter.mp hs0).2
    have hs1' : s1 ∈ D.S := (Finset.mem_filter.mp hs1).2
    exact D.mul_t_not_mem hs1' (hlin.symm ▸ hs0')
  -- Every `y : T` is the `.lin` of a UNIQUE element of `B`!
  have hB_lin_bij : ∀ y : T, ∃! b : Aff2 p T, b ∈ B ∧ b.lin = y := by
    intro y
    rcases D.hindex2 y with hyS | hytS
    · refine ⟨⟨0, y⟩, ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩, rfl⟩), rfl⟩, ?_⟩
      rintro b ⟨hb, hblin⟩
      rcases Finset.mem_union.mp hb with hb0 | hb1
      · rcases Finset.mem_image.mp hb0 with ⟨s, _, rfl⟩
        simp only at hblin; subst hblin; rfl
      · rcases Finset.mem_image.mp hb1 with ⟨s, hs, rfl⟩
        exfalso; simp only at hblin
        exact D.mul_t_not_mem (Finset.mem_filter.mp hs).2 (hblin.symm ▸ hyS)
    · refine ⟨⟨Aff2.act y v', y⟩, ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨y * D.t⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hytS⟩, by simp⟩), rfl⟩, ?_⟩
      rintro b ⟨hb, hblin⟩
      rcases Finset.mem_union.mp hb with hb0 | hb1
      · rcases Finset.mem_image.mp hb0 with ⟨s, hs, rfl⟩
        exfalso; simp only at hblin
        have hyS : y ∈ D.S := hblin ▸ (Finset.mem_filter.mp hs).2
        have : D.t⁻¹ = y⁻¹ * (y * D.t⁻¹) := by group
        have htinvS : D.t⁻¹ ∈ D.S := this ▸ D.S.mul_mem (D.S.inv_mem hyS) hytS
        exact D.ht_not_mem (by simpa using D.S.inv_mem htinvS)
      · rcases Finset.mem_image.mp hb1 with ⟨s, _, rfl⟩
        simp only at hblin; rw [hblin]
  have hB_card : B.card = Fintype.card T := by
    have hbij : Function.Bijective (fun b : B => b.1.lin) := by
      constructor
      · rintro ⟨b1, hb1⟩ ⟨b2, hb2⟩ hlin
        have hu := (hB_lin_bij b1.lin).unique ⟨hb1, rfl⟩ ⟨hb2, hlin.symm⟩
        exact Subtype.ext hu
      · intro y
        rcases (hB_lin_bij y).exists with ⟨b, hb, hblin⟩
        exact ⟨⟨b, hb⟩, hblin⟩
    simpa [Fintype.card_coe] using Fintype.card_of_bijective hbij
  refine ⟨A, B, C, hA_mem, hA_card, hB_card, hC_card, ?_⟩
  -- Now prove bijectivity of `(a, b, c) ↦ a * b * c` via cardinality + surjectivity!
  have hcard_tot : Fintype.card (A × B × C) = Fintype.card (Aff2 p T) := by
    simp only [Fintype.card_prod, Fintype.card_coe, hA_card, hB_card, hC_card, Aff2.card_eq]
    ring
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, hcard_tot⟩
  -- SURJECTIVITY: Given `g = (u, y) ∈ Aff2 p T`, split on `y ∈ S` vs `y ∉ S`!
  rintro ⟨u, y⟩
  rcases D.hindex2 y with hyS | hytS
  · -- Case `y ∈ S`: `y • e₀` is complementary to `e₁`, so `u = c • e₁ + x • (y • e₀)`!
    have hbij_vec := line_transversal_bijective D.B2.e₁_ne_zero (D.he₀_avoids_S y hyS)
    rcases hbij_vec.2 u with ⟨⟨c, x⟩, hcx⟩
    -- Pick `c_el = cOf x ∈ C`, and the unique `b ∈ B` with `b.lin = y * (rOf x)⁻¹`!
    rcases (hB_lin_bij (y * (rOf x)⁻¹)).exists with ⟨b, hbB, hblin⟩
    refine ⟨(⟨⟨c • D.B2.e₁, 1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩,
      ⟨b, hbB⟩, ⟨cOf x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩), ?_⟩
    -- Compute `b.vec` depending on whether `rOf x ∈ S` or `rOf x ∉ S`!
    have hprod_lin : (1 : T) * b.lin * rOf x = y := by rw [one_mul, hblin, inv_mul_cancel_right]
    have hprod_vec : c • D.B2.e₁ + Aff2.act 1 (b.vec + Aff2.act b.lin (Aff2.act (rOf x) (wOf x))) = u := by
      rw [Aff2.act_one, ← Aff2.act_mul, hblin, inv_mul_cancel_right]
      by_cases hrS : rOf x ∈ D.S
      · -- `y * (rOf x)⁻¹ ∈ S`, so `b = (0, y * (rOf x)⁻¹)`!
        have hbS : y * (rOf x)⁻¹ ∈ D.S := D.S.mul_mem hyS (D.S.inv_mem hrS)
        have hb_eq : b = ⟨0, y * (rOf x)⁻¹⟩ :=
          (hB_lin_bij (y * (rOf x)⁻¹)).unique ⟨hbB, hblin⟩
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩, rfl⟩), rfl⟩
        rw [hb_eq, zero_add, (hphi_S x hrS).1, Aff2.act_smul]
        exact hcx
      · -- `y * (rOf x)⁻¹ ∉ S`, so `b = (act (y * (rOf x)⁻¹) v', y * (rOf x)⁻¹)`!
        have hb_notS : y * (rOf x)⁻¹ ∉ D.S := D.mem_mul_not_mem hyS (D.inv_not_mem hrS)
        have hbtS : (y * (rOf x)⁻¹) * D.t⁻¹ ∈ D.S := (D.hindex2 _).resolve_left hb_notS
        have hb_eq : b = ⟨Aff2.act (y * (rOf x)⁻¹) v', y * (rOf x)⁻¹⟩ :=
          (hB_lin_bij (y * (rOf x)⁻¹)).unique ⟨hbB, hblin⟩
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbtS⟩, by simp⟩), rfl⟩
        rw [hb_eq]
        change c • D.B2.e₁ + (Aff2.act (y * (rOf x)⁻¹) v' + Aff2.act y (wOf x)) = u
        rw [Aff2.act_mul, add_comm (Aff2.act y (Aff2.act (rOf x)⁻¹ v')),
          ← Aff2.act_add, (hphi_notS x hrS).2, Aff2.act_smul]
        exact hcx
    ext
    · simpa [Aff2.mul_vec, Aff2.mul_lin, cOf, add_assoc] using hprod_vec
    · simpa [Aff2.mul_lin, cOf] using hprod_lin
  · -- Case `y ∉ S`: `y = s * t` with `s = y * t⁻¹ ∈ S`, so `y • e₁` is complementary to `e₁`!
    have hy_eq : (y * D.t⁻¹) * D.t = y := by simp
    have hy_avoids : ∀ c : ZMod p, Aff2.act y D.B2.e₁ ≠ c • D.B2.e₁ := by
      rw [← hy_eq]; exact D.he₁_avoids_St (y * D.t⁻¹) hytS
    have hbij_vec := line_transversal_bijective D.B2.e₁_ne_zero hy_avoids
    rcases hbij_vec.2 u with ⟨⟨c, z⟩, hcz⟩
    -- Use `x = σ.symm z`, so `σ x = z`!
    let x := σ.symm z
    have hσx : σ x = z := σ.apply_symm_apply z
    rcases (hB_lin_bij (y * (rOf x)⁻¹)).exists with ⟨b, hbB, hblin⟩
    refine ⟨(⟨⟨c • D.B2.e₁, 1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩,
      ⟨b, hbB⟩, ⟨cOf x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩), ?_⟩
    have hy_notS : y ∉ D.S := fun hyS =>
      D.ht_not_mem (by
        have : D.t = (y * D.t⁻¹)⁻¹ * y := by group
        rw [this]; exact D.S.mul_mem (D.S.inv_mem hytS) hyS)
    have hprod_lin : (1 : T) * b.lin * rOf x = y := by rw [one_mul, hblin, inv_mul_cancel_right]
    have hprod_vec : c • D.B2.e₁ + Aff2.act 1 (b.vec + Aff2.act b.lin (Aff2.act (rOf x) (wOf x))) = u := by
      rw [Aff2.act_one, ← Aff2.act_mul, hblin, inv_mul_cancel_right]
      by_cases hrS : rOf x ∈ D.S
      · -- `y ∉ S`, `rOf x ∈ S` ⇒ `y * (rOf x)⁻¹ ∉ S`, so `b = (act (y * (rOf x)⁻¹) v', ...)`!
        have hb_notS : y * (rOf x)⁻¹ ∉ D.S := D.not_mem_mul_mem hy_notS (D.S.inv_mem hrS)
        have hbtS : (y * (rOf x)⁻¹) * D.t⁻¹ ∈ D.S := (D.hindex2 _).resolve_left hb_notS
        have hb_eq : b = ⟨Aff2.act (y * (rOf x)⁻¹) v', y * (rOf x)⁻¹⟩ :=
          (hB_lin_bij (y * (rOf x)⁻¹)).unique ⟨hbB, hblin⟩
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbtS⟩, by simp⟩), rfl⟩
        rw [hb_eq]
        change c • D.B2.e₁ + (Aff2.act (y * (rOf x)⁻¹) v' + Aff2.act y (wOf x)) = u
        rw [Aff2.act_mul, add_comm (Aff2.act y (Aff2.act (rOf x)⁻¹ v')),
          ← Aff2.act_add, (hphi_S x hrS).2, hσx, Aff2.act_smul]
        exact hcz
      · -- `y ∉ S`, `rOf x ∉ S` ⇒ `y * (rOf x)⁻¹ ∈ S`, so `b = (0, ...)`!
        have hbS : y * (rOf x)⁻¹ ∈ D.S := D.not_mem_mul_not_mem hy_notS (D.inv_not_mem hrS)
        have hb_eq : b = ⟨0, y * (rOf x)⁻¹⟩ :=
          (hB_lin_bij (y * (rOf x)⁻¹)).unique ⟨hbB, hblin⟩
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩, rfl⟩), rfl⟩
        rw [hb_eq, zero_add, (hphi_notS x hrS).1, hσx, Aff2.act_smul]
        exact hcz
    ext
    · simpa [Aff2.mul_vec, Aff2.mul_lin, cOf, add_assoc] using hprod_vec
    · simpa [Aff2.mul_lin, cOf] using hprod_lin

end Index2Data
end RookPlacement
end PmpFactorizations
