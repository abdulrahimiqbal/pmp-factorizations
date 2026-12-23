import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Basic Definitions for Exact $(p, m, p)$-Factorizations and Affine Groups

This module defines:
1. Exact 3-factorizations `ExactFactorization3 G A B C` and subgroup-anchored
   $(p, |G|/p^2, p)$-factorizations `HasSubgroupPmpFactorization G p`.
2. The affine semidirect product `Aff2 p T = (Fin 2 → ZMod p) ⋊ T` for any
   subgroup `T ≤ GL(2, ZMod p)`, with an explicit transparent `Group` instance.
3. Basic cardinality and inversion lemmas.
-/

namespace PmpFactorizations

/-- Three finite subsets `A, B, C` of a group `G` form an exact factorization
`G = A B C` if multiplication `(a, b, c) ↦ a * b * c` is a bijection
`A × B × C → G`. -/
def ExactFactorization3 (G : Type*) [Group G] (A B C : Finset G) : Prop :=
  Function.Bijective (fun t : A × B × C => (t.1 : G) * (t.2.1 : G) * (t.2.2 : G))

/-- A finite group `G` admits a subgroup-anchored $(p, |G|/p^2, p)$-factorization
if there exist a subgroup `H ≤ G` of order `p` and subsets `B, C ⊆ G` with
`|C| = p` such that `G = H B C` is exact. -/
def HasSubgroupPmpFactorization (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) : Prop :=
  ∃ (H : Subgroup G) (A B C : Finset G),
    (∀ g, g ∈ A ↔ g ∈ H) ∧ A.card = p ∧ C.card = p ∧ ExactFactorization3 G A B C

lemma exactFactorization3_card {G : Type*} [Group G] [Fintype G]
    {A B C : Finset G} (h : ExactFactorization3 G A B C) :
    A.card * B.card * C.card = Fintype.card G := by
  have hcard := Fintype.card_of_bijective h
  simp only [Fintype.card_prod, Fintype.card_coe] at hcard
  linarith [mul_assoc A.card B.card C.card]

/-- Reversing an exact factorization `G = A B C` gives `G = C⁻¹ B⁻¹ A⁻¹`. -/
lemma exactFactorization3_inv {G : Type*} [Group G] [DecidableEq G]
    {A B C : Finset G} (h : ExactFactorization3 G A B C) :
    ExactFactorization3 G (C.image (·⁻¹)) (B.image (·⁻¹)) (A.image (·⁻¹)) := by
  have hbij := h
  constructor
  · rintro ⟨⟨c1, hc1⟩, ⟨b1, hb1⟩, ⟨a1, ha1⟩⟩ ⟨⟨c2, hc2⟩, ⟨b2, hb2⟩, ⟨a2, ha2⟩⟩ heq
    rcases Finset.mem_image.mp hc1 with ⟨c1', hc1', rfl⟩
    rcases Finset.mem_image.mp hb1 with ⟨b1', hb1', rfl⟩
    rcases Finset.mem_image.mp ha1 with ⟨a1', ha1', rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨c2', hc2', rfl⟩
    rcases Finset.mem_image.mp hb2 with ⟨b2', hb2', rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨a2', ha2', rfl⟩
    have hinv : a1' * b1' * c1' = a2' * b2' * c2' := by
      have h1 := congrArg (·⁻¹) heq
      simp only [mul_inv_rev, inv_inv, mul_assoc] at h1
      simpa only [mul_assoc] using h1
    have hprod := hbij.1 (a₁ := (⟨a1', ha1'⟩, ⟨b1', hb1'⟩, ⟨c1', hc1'⟩))
      (a₂ := (⟨a2', ha2'⟩, ⟨b2', hb2'⟩, ⟨c2', hc2'⟩)) hinv
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hprod ⊢
    exact ⟨congrArg (·⁻¹) hprod.2.2, congrArg (·⁻¹) hprod.2.1, congrArg (·⁻¹) hprod.1⟩
  · intro g
    rcases hbij.2 g⁻¹ with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, habc⟩
    refine ⟨(⟨c⁻¹, Finset.mem_image_of_mem _ hc⟩, ⟨b⁻¹, Finset.mem_image_of_mem _ hb⟩,
      ⟨a⁻¹, Finset.mem_image_of_mem _ ha⟩), ?_⟩
    have h1 := congrArg (·⁻¹) habc
    simp only [mul_inv_rev, inv_inv, mul_assoc] at h1
    simpa only [mul_assoc] using h1

/-- Shorthand for `GL(2, ZMod p)`. -/
abbrev GL2 (p : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod p)

/-- The affine semidirect product `Aff2 p T = (Fin 2 → ZMod p) ⋊ T` with
multiplication `(u, r) * (v, s) = (u + r • v, r * s)`. -/
@[ext]
structure Aff2 (p : ℕ) (T : Subgroup (GL2 p)) where
  vec : Fin 2 → ZMod p
  lin : T
deriving DecidableEq

namespace Aff2

variable {p : ℕ} {T : Subgroup (GL2 p)}

/-- Matrix-vector action of `r ∈ T ≤ GL(2, ZMod p)` on `Fin 2 → ZMod p`. -/
def act (r : T) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Matrix.mulVec (r.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) v

@[simp] lemma act_one (v : Fin 2 → ZMod p) : act (1 : T) v = v := by
  simp [act]

@[simp] lemma act_mul (r s : T) (v : Fin 2 → ZMod p) :
    act (r * s) v = act r (act s v) := by
  simp [act, Matrix.mulVec_mulVec]

@[simp] lemma act_add (r : T) (u v : Fin 2 → ZMod p) :
    act r (u + v) = act r u + act r v := by
  simp [act, Matrix.mulVec_add]

@[simp] lemma act_zero (r : T) : act r 0 = 0 := by
  simp [act]

@[simp] lemma act_neg (r : T) (v : Fin 2 → ZMod p) :
    act r (-v) = -act r v := by
  simp [act, Matrix.mulVec_neg]

@[simp] lemma act_smul (r : T) (c : ZMod p) (v : Fin 2 → ZMod p) :
    act r (c • v) = c • act r v := by
  simp [act, Matrix.mulVec_smul]

@[simp] lemma act_inv_act (r : T) (v : Fin 2 → ZMod p) :
    act r⁻¹ (act r v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] lemma act_act_inv (r : T) (v : Fin 2 → ZMod p) :
    act r (act r⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

instance : Group (Aff2 p T) where
  mul x y := ⟨x.vec + act x.lin y.vec, x.lin * y.lin⟩
  one := ⟨0, 1⟩
  inv x := ⟨-act x.lin⁻¹ x.vec, x.lin⁻¹⟩
  mul_assoc a b c := by
    apply Aff2.ext
    · change (a.vec + act a.lin b.vec) + act (a.lin * b.lin) c.vec =
        a.vec + act a.lin (b.vec + act b.lin c.vec)
      rw [act_mul, act_add, add_assoc]
    · exact mul_assoc a.lin b.lin c.lin
  one_mul a := by
    apply Aff2.ext
    · change 0 + act 1 a.vec = a.vec
      rw [act_one, zero_add]
    · exact one_mul a.lin
  mul_one a := by
    apply Aff2.ext
    · change a.vec + act a.lin 0 = a.vec
      rw [act_zero, add_zero]
    · exact mul_one a.lin
  inv_mul_cancel a := by
    apply Aff2.ext
    · change -act a.lin⁻¹ a.vec + act a.lin⁻¹ a.vec = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel a.lin

@[simp] lemma mul_vec (x y : Aff2 p T) : (x * y).vec = x.vec + act x.lin y.vec := rfl
@[simp] lemma mul_lin (x y : Aff2 p T) : (x * y).lin = x.lin * y.lin := rfl
@[simp] lemma one_vec : (1 : Aff2 p T).vec = 0 := rfl
@[simp] lemma one_lin : (1 : Aff2 p T).lin = 1 := rfl
@[simp] lemma inv_vec (x : Aff2 p T) : x⁻¹.vec = -act x.lin⁻¹ x.vec := rfl
@[simp] lemma inv_lin (x : Aff2 p T) : x⁻¹.lin = x.lin⁻¹ := rfl

/-- Equivalence `Aff2 p T ≃ (Fin 2 → ZMod p) × T`, giving a `Fintype` instance. -/
def equivProd : Aff2 p T ≃ (Fin 2 → ZMod p) × T where
  toFun x := (x.vec, x.lin)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] [Fintype T] : Fintype (Aff2 p T) :=
  Fintype.ofEquiv _ equivProd.symm

lemma card_eq [NeZero p] [Fintype T] :
    Fintype.card (Aff2 p T) = p ^ 2 * Fintype.card T := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- The line subgroup `H(e₁) = { (c • e₁, 1) : c ∈ ZMod p } ≤ Aff2 p T`. -/
def lineSubgroup (e₁ : Fin 2 → ZMod p) : Subgroup (Aff2 p T) where
  carrier := { g | ∃ c : ZMod p, g = ⟨c • e₁, 1⟩ }
  mul_mem' := by
    rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩
    refine ⟨c1 + c2, ?_⟩
    apply Aff2.ext
    · change c1 • e₁ + act 1 (c2 • e₁) = (c1 + c2) • e₁
      rw [act_one, add_smul]
    · change (1 : T) * 1 = 1; exact mul_one 1
  one_mem' := ⟨0, by apply Aff2.ext <;> simp⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    apply Aff2.ext
    · change -act (1 : T)⁻¹ (c • e₁) = (-c) • e₁
      rw [inv_one, act_one, neg_smul]
    · change (1 : T)⁻¹ = 1; exact inv_one

end Aff2
end PmpFactorizations
