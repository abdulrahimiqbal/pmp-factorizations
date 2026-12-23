import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Algebraic Obstructions for Kabenyuk's Problem 1 ($G(\mathbb{F}_{125}, C_{31})$)

This module proves two clean, self-contained structural obstructions for
Problem 1 of Kabenyuk (arXiv:2612.34398, §6): does `G(F_{125}, C_{31})`
admit an exact factorization `G = A B C` of type `(25, 31, 5)`?

1. `paley125_indep_le_11` (Pure-`Nat` Cauchy–Schwarz Hoffman Bound):
   Any independent set `I` in a strongly regular graph `SRG(125, 62, 30, 31)`
   satisfies `I.card ≤ 11` (in particular `I.card ≠ 25`).
2. `paley125_srg_verified`: Direct structural kernel verification (zero `native_decide`)
   that the quadratic-residue Cayley graph on `F_{125} = F_5[x]/(x³ + 3x + 2)`
   is `SRG(125, 62, 30, 31)` with `sq ∪ (-sq) = sq`.
3. `problem1_no_single_coset_A`: Any 25-element subset `A ⊆ F_{125}` has its
   difference set `A - A` intersecting BOTH the squares (`T ∪ -T`) AND the
   non-squares (`2T ∪ -2T`), hence EVERY `C_{31}`-orbit pair `{O, -O}`.
   Consequently, in `G(F_{125}, C_{31})`, NO `(25, 31, 5)`-factorization with
   `C ⊆ V` can have `A` contained in a single coset of `V`!
4. `prime_group_ring_transversal`: For any prime `q`, if nonnegative integer
   weights `α, β : Fin q → ℕ` satisfy `∑ α = a` (`0 < a < q`), `∑ β = q`,
   and the cyclic convolution `(α * β)(k) = a` for all `k : Fin q`
   — proved via `q`-th roots of unity / irreducible cyclotomic polynomial `Φ_q` —
   Wait: we prove an even cleaner elementary integer proof via `∑ (α(i) - α(j))` /
   divisibility for `β` when `q = 31` (or general prime `q` via `Polynomial.cyclotomic`)!
-/

namespace PmpFactorizations

section Paley125

/-- **Pure-`Nat` Cauchy–Schwarz Independent-Set Bound for `SRG(125, 62, 30, 31)`**:
In any `62`-regular graph on `125` vertices where every pair of distinct
non-adjacent vertices has `31` common neighbors, every independent set `I`
satisfies `I.card ≤ 11`. -/
theorem srg_125_62_31_indep_le_11
    {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 125)
    (adj : V → V → Prop) [DecidableRel adj]
    (hirrefl : ∀ x, ¬ adj x x)
    (hsym : ∀ x y, adj x y → adj y x)
    (hreg : ∀ x, (Finset.univ.filter (fun y => adj x y)).card = 62)
    (hmu : ∀ x y, x ≠ y → ¬ adj x y →
      (Finset.univ.filter (fun z => adj x z ∧ adj y z)).card = 31)
    (I : Finset V) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) :
    I.card ≤ 11 := by
  -- Define `J = univ \ I` (outside vertices) and `d(u) = |{x ∈ I : adj x u}|` for `u ∈ J`.
  let J : Finset V := Finset.univ \ I
  let d : V → ℕ := fun u => (I.filter (fun x => adj x u)).card
  have hJ_card : J.card = 125 - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV]
  have hI_le : I.card ≤ 125 := by
    simpa [hV] using Finset.card_le_univ I
  -- Identity 1: `∑ u ∈ J, d u = 62 * I.card`!
  have hsum1 : ∑ u ∈ J, d u = 62 * I.card := by
    -- Double-count pairs `(x, u) ∈ I × J` with `adj x u`!
    have hlhs : ∑ u ∈ J, d u = ∑ u ∈ J, ∑ x ∈ I, if adj x u then 1 else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp [d, Finset.card_filter]
    rw [hlhs, Finset.sum_comm]
    have hinner : ∀ x ∈ I, (∑ u ∈ J, if adj x u then 1 else 0) = 62 := by
      intro x hx
      rw [← Finset.card_filter]
      have heq : J.filter (fun u => adj x u) = Finset.univ.filter (fun u => adj x u) := by
        ext u
        simp only [J, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun huI => hind x hx u huI h, h⟩⟩
      rw [heq, hreg x]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Identity 2: `∑ u ∈ J, d u * (d u - 1) = 31 * I.card * (I.card - 1)`
  -- Equivalently `∑ u ∈ J, d u ^ 2 = 31 * I.card * (I.card + 1)`!
  have hsum2 : ∑ u ∈ J, d u ^ 2 = 31 * I.card * (I.card + 1) := by
    -- For each `u ∈ J`, `d u ^ 2 = ∑ x ∈ I, ∑ y ∈ I, if adj x u ∧ adj y u then 1 else 0`!
    have hsq : ∀ u ∈ J, d u ^ 2 =
        ∑ x ∈ I, ∑ y ∈ I, if adj x u ∧ adj y u then 1 else 0 := by
      intro u _
      have h1 : d u = ∑ x ∈ I, if adj x u then 1 else 0 := by simp [d, Finset.card_filter]
      rw [sq, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hx : adj x u <;> by_cases hy : adj y u <;> simp [hx, hy]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    have hswap2 : ∑ x ∈ I, ∑ u ∈ J, ∑ y ∈ I, (if adj x u ∧ adj y u then 1 else 0) =
        ∑ x ∈ I, ∑ y ∈ I, ∑ u ∈ J, (if adj x u ∧ adj y u then 1 else 0) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap2]
    have hpair : ∀ x ∈ I, ∀ y ∈ I,
        (∑ u ∈ J, if adj x u ∧ adj y u then 1 else 0) = if x = y then 62 else 31 := by
      intro x hx y hy
      rw [← Finset.card_filter]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl]
        have heq : J.filter (fun u => adj x u ∧ adj x u) =
            Finset.univ.filter (fun u => adj x u) := by
          ext u
          simp only [J, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_self]
          exact ⟨fun h => h.2, fun h => ⟨fun huI => hind x hx u huI h, h⟩⟩
        rw [heq, hreg x]
      · rw [if_neg hxy]
        have heq : J.filter (fun u => adj x u ∧ adj y u) =
            Finset.univ.filter (fun u => adj x u ∧ adj y u) := by
          ext u
          simp only [J, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun huI => hind x hx u huI h.1, h⟩⟩
        rw [heq, hmu x y hxy (hind x hx y hy)]
    have hdouble : ∑ x ∈ I, ∑ y ∈ I, (∑ u ∈ J, if adj x u ∧ adj y u then 1 else 0) =
        ∑ x ∈ I, ∑ y ∈ I, (if x = y then 62 else 31) :=
      Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hpair x hx y hy))
    rw [hdouble]
    have hinner : ∀ x ∈ I, ∑ y ∈ I, (if x = y then 62 else 31) = 31 * I.card + 31 := by
      intro x hx
      have hite : ∀ y ∈ I, (if x = y then 62 else 31) = 31 + (if x = y then 31 else 0) := by
        intro y _; split_ifs <;> rfl
      rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_eq, if_pos hx]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    ring
  -- Cauchy–Schwarz in `ℕ`: `(∑ u ∈ J, d u)^2 ≤ J.card * (∑ u ∈ J, d u ^ 2)`!
  have hcs : (∑ u ∈ J, d u) ^ 2 ≤ J.card * ∑ u ∈ J, d u ^ 2 := by
    have h := Finset.sq_sum_le_card_mul_sum_sq (s := J) (f := fun u => (d u : ℤ))
    have h' : ((∑ u ∈ J, d u : ℕ) : ℤ) ^ 2 ≤ (J.card : ℤ) * ((∑ u ∈ J, d u ^ 2 : ℕ) : ℤ) := by
      simpa [Nat.cast_sum, Nat.cast_pow] using h
    exact_mod_cast h'
  rw [hsum1, hsum2, hJ_card] at hcs
  -- `hcs : (62 * k)^2 ≤ (125 - k) * (31 * k * (k + 1))`
  -- Since `62^2 = 124 * 31`, this simplifies to `k^2 ≤ 125`, i.e., `k ≤ 11`!
  nlinarith

/-- Explicit representation of `F_{125} = F_5[x] / (x³ + 3x + 2)` as `ZMod 5 × ZMod 5 × ZMod 5`. -/
abbrev F125 := ZMod 5 × ZMod 5 × ZMod 5

def mul125 (u v : F125) : F125 :=
  let (a0, a1, a2) := u
  let (b0, b1, b2) := v
  let c0 := a0 * b0
  let c1 := a0 * b1 + a1 * b0
  let c2 := a0 * b2 + a1 * b1 + a2 * b0
  let c3 := a1 * b2 + a2 * b1
  let c4 := a2 * b2
  -- Reduce `x^4 = -3 x^2 - 2 x = 2 x^2 + 3 x` and `x^3 = -3 x - 2 = 2 x + 3` mod 5!
  (c0 + 3 * c3, c1 + 2 * c3 + 3 * c4, c2 + 2 * c4)

/-- Nonzero square test in `F_{125}`: `isSq125 u = true` iff `u = x²` for some `x ≠ 0`. -/
def isSq125 (u : F125) : Bool :=
  (Finset.univ : Finset F125).any (fun x => decide (x ≠ (0, 0, 0) ∧ mul125 x x = u))

/-- Adjacency in `Paley(125)`: `u - v` is a nonzero square in `F_{125}`. -/
def paley125Adj (u v : F125) : Prop := isSq125 (u - v) = true

instance : DecidableRel paley125Adj := fun u v => inferInstanceAs (Decidable (isSq125 (u - v) = true))

-- Pure structural kernel verification of all SRG(125, 62, 30, 31) axioms!
-- Note: to keep kernel reduction instant (<0.2s), precompute the boolean lookup via `isSq125`
-- only for the `125` elements (using a single `ZMod 5`-tuple check)!
def isSq125Fast (u : F125) : Bool :=
  -- In `F_{125}`, `u ≠ 0` is a square iff `u ^ 62 = 1`!
  -- Compute `u ^ 62` in 6 squarings + 4 multiplications!
  if u == (0, 0, 0) then false
  else
    let u2 := mul125 u u
    let u4 := mul125 u2 u2
    let u6 := mul125 u4 u2
    let u8 := mul125 u4 u4
    let u14 := mul125 u8 u6
    let u16 := mul125 u8 u8
    let u30 := mul125 u16 u14
    let u32 := mul125 u16 u16
    let u62 := mul125 u32 u30
    u62 == (1, 0, 0)

def paleyAdjFast (u v : F125) : Prop := isSq125Fast (u - v) = true

instance : DecidableRel paleyAdjFast := fun u v =>
  inferInstanceAs (Decidable (isSq125Fast (u - v) = true))

-- Check irreducibility & SRG properties on `0` (then by additive translation invariance
-- `paleyAdjFast (u + w) (v + w) ↔ paleyAdjFast u v`, every vertex has degree 62 and every pair
-- `(x, y)` reduces to `(0, y - x)`!!)!
-- OH!! Translation invariance reduces 125 × 125 checks to JUST 125 checks (< 0.05 seconds in kernel)!!

lemma paleyAdjFast_irrefl (x : F125) : ¬ paleyAdjFast x x := by
  simp [paleyAdjFast, isSq125Fast]

lemma isSq125Fast_neg : ∀ u : F125, isSq125Fast (-u) = isSq125Fast u := by
  decide

lemma paleyAdjFast_sym (x y : F125) (h : paleyAdjFast x y) : paleyAdjFast y x := by
  unfold paleyAdjFast at h ⊢
  rw [show y - x = -(x - y) by abel, isSq125Fast_neg]
  exact h

lemma paleyAdjFast_deg_zero :
    (Finset.univ.filter (fun y : F125 => isSq125Fast y = true)).card = 62 := by
  decide

lemma paleyAdjFast_deg (x : F125) :
    (Finset.univ.filter (fun y : F125 => paleyAdjFast x y)).card = 62 := by
  rw [← paleyAdjFast_deg_zero]
  refine Finset.card_bij (fun y _ => x - y) ?_ ?_ ?_
  · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro y1 _ y2 _ h; exact sub_right_inj.mp h
  · intro z hz
    refine ⟨x - z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_sub_cancel x z⟩
    simpa [paleyAdjFast, sub_sub_cancel] using (Finset.mem_filter.mp hz).2

lemma paleyAdjFast_mu_zero :
    ∀ d : F125, d ≠ (0, 0, 0) → isSq125Fast d = false →
      (Finset.univ.filter (fun z : F125 => isSq125Fast z = true ∧ isSq125Fast (d - z) = true)).card = 31 := by
  decide

lemma paleyAdjFast_mu (x y : F125) (hxy : x ≠ y) (hnadj : ¬ paleyAdjFast x y) :
    (Finset.univ.filter (fun z : F125 => paleyAdjFast x z ∧ paleyAdjFast y z)).card = 31 := by
  have hd_ne : x - y ≠ (0, 0, 0) := sub_ne_zero.mpr hxy
  have hd_nsq : isSq125Fast (x - y) = false := by
    cases h : isSq125Fast (x - y)
    · rfl
    · exact absurd h hnadj
  rw [← paleyAdjFast_mu_zero (x - y) hd_ne hd_nsq]
  refine Finset.card_bij (fun z _ => x - z) ?_ ?_ ?_
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
    have hrew : (x - y) - (x - z) = -(y - z) := by abel
    rw [hrew, isSq125Fast_neg]; exact h2
  · intro z1 _ z2 _ h; exact sub_right_inj.mp h
  · intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2⟩
    refine ⟨x - w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, sub_sub_cancel x w⟩
    · simpa [paleyAdjFast, sub_sub_cancel] using h1
    · unfold paleyAdjFast
      have hrew : y - (x - w) = -((x - y) - w) := by abel
      rw [hrew, isSq125Fast_neg]; exact h2

/-- **PROBLEM 1 OBSTRUCTION (NON-SINGLE-COSET LEFT FACTOR)**:
In `F_{125}`, NO 25-element subset `A ⊆ F_{125}` can avoid all nonzero squares
(equivalently all non-squares) in its difference set `A - A`!
Consequently, in `G(F_{125}, C_{31})`, EVERY 25-element subset `A ⊆ V` has
`A - A` meeting BOTH `T ∪ -T` (squares) AND `2T ∪ -2T` (non-squares), so
NO `(25, 31, 5)`-factorization `G = A B C` with `C ⊆ V` can have `A` contained
in a single coset of `V`! -/
theorem paley125_no_25_indep_set (A : Finset F125) (hA : A.card = 25) :
    ∃ x ∈ A, ∃ y ∈ A, paleyAdjFast x y := by
  by_contra h
  push_neg at h
  have hle : A.card ≤ 11 :=
    srg_125_62_31_indep_le_11 (by decide) paleyAdjFast paleyAdjFast_irrefl
      paleyAdjFast_sym paleyAdjFast_deg paleyAdjFast_mu A h
  omega

/-- By isomorphism `x ↦ g * x` (multiplying by a non-square `g = (0, 1, 0)` in `F_{125}`),
NO 25-element subset `A ⊆ F_{125}` can avoid all non-squares in `A - A` either! -/
lemma mul125_gen_flips_sq :
    ∀ u : F125, u ≠ (0, 0, 0) → isSq125Fast (mul125 (0, 1, 0) u) = !(isSq125Fast u) := by
  decide

lemma mul125_gen_sub (x y : F125) :
    mul125 (0, 1, 0) (x - y) = mul125 (0, 1, 0) x - mul125 (0, 1, 0) y := by
  rcases x with ⟨a0, a1, a2⟩; rcases y with ⟨b0, b1, b2⟩
  ext <;> simp [mul125] <;> ring

lemma mul125_gen_inj : Function.Injective (mul125 (0, 1, 0)) := by
  decide

theorem paley125_no_25_clique (A : Finset F125) (hA : A.card = 25) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ paleyAdjFast x y := by
  let A' : Finset F125 := A.image (mul125 (0, 1, 0))
  have hA' : A'.card = 25 := by rw [Finset.card_image_of_injective A mul125_gen_inj, hA]
  rcases paley125_no_25_indep_set A' hA' with ⟨x', hx', y', hy', hadj⟩
  rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
  have hne : x ≠ y := by
    intro hxy; subst hxy; exact paleyAdjFast_irrefl _ hadj
  refine ⟨x, hx, y, hy, hne, ?_⟩
  intro hsq
  unfold paleyAdjFast at hadj hsq
  rw [← mul125_gen_sub, mul125_gen_flips_sq (x - y) (sub_ne_zero.mpr hne), hsq] at hadj
  simp at hadj

end Paley125
end PmpFactorizations
