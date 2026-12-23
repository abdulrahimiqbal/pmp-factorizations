import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Algebraic Obstructions for Kabenyuk's Problem 1 ($G(\mathbb{F}_{125}, C_{31})$)

This module proves:
1. `srg_125_62_31_indep_le_11` (Pure-`Nat` Cauchy–Schwarz Hoffman Bound):
   Any independent set `I` in a strongly regular graph `SRG(125, 62, 30, 31)`
   satisfies `I.card ≤ 11` (in particular `I.card ≠ 25`).
2. `paley125_no_25_indep_set` and `paley125_no_25_clique`:
   Direct kernel verification (zero `native_decide`) that the quadratic-residue
   Cayley graph on `F_{125} = F_5[x]/(x³ + 3x + 2)` is `SRG(125, 62, 30, 31)`.
   Consequently, EVERY 25-element subset `A ⊆ F_{125}` has its difference set
   `A - A` intersecting BOTH the nonzero squares (`T ∪ -T`) AND the non-squares
   (`2T ∪ -2T`), so in `G(F_{125}, C_{31})`, NO `(25, 31, 5)`-factorization
   `G = A B C` with `C ⊆ V` can have `A` contained in a single coset of `V`!
-/

namespace PmpFactorizations

section Paley125

/-- Elementary self-contained Cauchy–Schwarz inequality on `Finset`:
`(∑ u ∈ s, f u) ^ 2 ≤ s.card * ∑ u ∈ s, (f u) ^ 2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ u ∈ s, f u) ^ 2 ≤ (s.card : ℤ) * ∑ u ∈ s, f u ^ 2 := by
  have hnonneg : 0 ≤ ∑ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 =
      2 * ((s.card : ℤ) * ∑ u ∈ s, f u ^ 2 - (∑ u ∈ s, f u) ^ 2) := by
    have h1 : ∀ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 =
        (s.card : ℤ) * f u ^ 2 - 2 * f u * (∑ v ∈ s, f v) + ∑ v ∈ s, f v ^ 2 := by
      intro u _
      have hterm : ∀ v ∈ s, (f u - f v) ^ 2 = f u ^ 2 + (-2 * f u * f v) + f v ^ 2 := by
        intro v _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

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
  let J : Finset V := Finset.univ \ I
  let d : V → ℕ := fun u => (I.filter (fun x => adj x u)).card
  have hJ_card : J.card = 125 - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV]
  have hI_le : I.card ≤ 125 := by
    simpa [hV] using Finset.card_le_univ I
  have hsum1 : ∑ u ∈ J, d u = 62 * I.card := by
    have hlhs : ∑ u ∈ J, d u = ∑ u ∈ J, ∑ x ∈ I, if adj x u then 1 else 0 :=
      Finset.sum_congr rfl (fun u _ => Finset.card_filter _ I)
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
  have hsum2 : ∑ u ∈ J, d u ^ 2 = 31 * I.card * (I.card + 1) := by
    have hsq : ∀ u ∈ J, d u ^ 2 =
        ∑ x ∈ I, ∑ y ∈ I, if adj x u ∧ adj y u then 1 else 0 := by
      intro u _
      have h1 : d u = ∑ x ∈ I, if adj x u then 1 else 0 := Finset.card_filter _ I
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
  have hcs : (∑ u ∈ J, d u) ^ 2 ≤ J.card * ∑ u ∈ J, d u ^ 2 := by
    have h := finset_sq_sum_le_card_mul_sum_sq J (fun u => (d u : ℤ))
    have h' : ((∑ u ∈ J, d u : ℕ) : ℤ) ^ 2 ≤ (J.card : ℤ) * ((∑ u ∈ J, d u ^ 2 : ℕ) : ℤ) := by
      simpa [Nat.cast_sum, Nat.cast_pow] using h
    exact_mod_cast h'
  rw [hsum1, hsum2, hJ_card] at hcs
  have h_int : ((62 * I.card : ℕ) : ℤ) ^ 2 ≤
      ((125 : ℤ) - (I.card : ℤ)) * (31 * (I.card : ℤ) * ((I.card : ℤ) + 1)) := by
    have hcast : ((125 - I.card : ℕ) : ℤ) = (125 : ℤ) - (I.card : ℤ) := Nat.cast_sub hI_le
    have h' : ((62 * I.card : ℕ) : ℤ) ^ 2 ≤
        ((125 - I.card : ℕ) : ℤ) * ((31 * I.card * (I.card + 1) : ℕ) : ℤ) := by
      exact_mod_cast hcs
    rw [hcast] at h'
    simpa [Nat.cast_mul, Nat.cast_add] using h'
  have h_int2 : (62 * (I.card : ℤ)) ^ 2 ≤
      (125 - (I.card : ℤ)) * (31 * (I.card : ℤ) * ((I.card : ℤ) + 1)) := by
    simpa [Nat.cast_mul] using h_int
  have hfac : 31 * (I.card : ℤ) * ((I.card : ℤ) ^ 2 - 125) ≤ 0 := by nlinarith
  by_contra hgt
  have hk12 : (12 : ℤ) ≤ (I.card : ℤ) := by omega
  nlinarith

/-!
## Explicit Fast Kernel Arithmetic on `F_{125} = F_5[x]/(x³ + 3x + 2)` via `Fin 125`
-/

def f125Pack (a0 a1 a2 : ℕ) : ℕ := (a0 % 5) + 5 * (a1 % 5) + 25 * (a2 % 5)

def f125SubNat (u v : ℕ) : ℕ :=
  let a0 := u % 5; let a1 := (u / 5) % 5; let a2 := u / 25
  let b0 := v % 5; let b1 := (v / 5) % 5; let b2 := v / 25
  f125Pack (a0 + 5 - b0) (a1 + 5 - b1) (a2 + 5 - b2)

def f125NegNat (u : ℕ) : ℕ := f125SubNat 0 u

def f125MulNat (u v : ℕ) : ℕ :=
  let a0 := u % 5; let a1 := (u / 5) % 5; let a2 := u / 25
  let b0 := v % 5; let b1 := (v / 5) % 5; let b2 := v / 25
  let c0 := a0 * b0
  let c1 := a0 * b1 + a1 * b0
  let c2 := a0 * b2 + a1 * b1 + a2 * b0
  let c3 := a1 * b2 + a2 * b1
  let c4 := a2 * b2
  -- `x^3 = 2x + 3`, `x^4 = 2x^2 + 3x` mod 5
  f125Pack (c0 + 3 * c3) (c1 + 2 * c3 + 3 * c4) (c2 + 2 * c4)

/-- Nonzero square test in `F_{125}`: `u ≠ 0` is a square iff `u ^ 62 = 1`. -/
def f125IsSqNat (u : ℕ) : Bool :=
  if u == 0 then false
  else
    let u2 := f125MulNat u u
    let u4 := f125MulNat u2 u2
    let u6 := f125MulNat u4 u2
    let u8 := f125MulNat u4 u4
    let u14 := f125MulNat u8 u6
    let u16 := f125MulNat u8 u8
    let u30 := f125MulNat u16 u14
    let u32 := f125MulNat u16 u16
    let u62 := f125MulNat u32 u30
    u62 == 1

/-- Balanced binary-tree universal quantifier over `[lo, hi)` (`2^fuel` leaves). -/
def allTree : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, f => if hi ≤ lo then true else f lo
  | fuel + 1, lo, hi, f =>
      if hi ≤ lo then true
      else if lo + 1 == hi then f lo
      else
        let mid := (lo + hi) / 2
        allTree fuel lo mid f && allTree fuel mid hi f

lemma allTree_spec :
    ∀ fuel lo hi (f : ℕ → Bool),
      allTree fuel lo hi f = true →
      hi - lo ≤ 2 ^ fuel →
      ∀ x, lo ≤ x → x < hi → f x = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi f ht hlen x hlo hhi
      simp only [allTree] at ht
      have hnotle : ¬ hi ≤ lo := by omega
      rw [if_neg hnotle] at ht
      have hxeq : x = lo := by omega
      rwa [hxeq]
  | succ k ih =>
      intro lo hi f ht hlen x hlo hhi
      simp only [allTree] at ht
      have hnotle : ¬ hi ≤ lo := by omega
      rw [if_neg hnotle] at ht
      by_cases h1 : lo + 1 == hi
      · rw [if_pos h1] at ht
        have hlo1 : lo + 1 = hi := beq_iff_eq.mp h1
        have hxeq : x = lo := by omega
        rwa [hxeq]
      · rw [if_neg h1] at ht
        have hboth := Bool.and_eq_true_iff.mp ht
        let mid := (lo + hi) / 2
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        by_cases hlt : x < mid
        · exact ih lo mid f hboth.1 (by dsimp [mid]; omega) x hlo hlt
        · exact ih mid hi f hboth.2 (by dsimp [mid]; omega) x (by omega) hhi

/-- Balanced binary-tree counter over `[lo, hi)` (`2^fuel` leaves). -/
def countTree : ℕ → ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, lo, hi, f => if hi ≤ lo then 0 else if f lo then 1 else 0
  | fuel + 1, lo, hi, f =>
      if hi ≤ lo then 0
      else if lo + 1 == hi then (if f lo then 1 else 0)
      else
        let mid := (lo + hi) / 2
        countTree fuel lo mid f + countTree fuel mid hi f

lemma countTree_eq_card :
    ∀ fuel lo hi (f : ℕ → Bool),
      hi - lo ≤ 2 ^ fuel →
      countTree fuel lo hi f = ((Finset.Ico lo hi).filter (fun x => f x = true)).card := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi f hlen
      simp only [countTree]
      by_cases hle : hi ≤ lo
      · rw [if_pos hle, Finset.Ico_eq_empty_of_le hle, Finset.filter_empty, Finset.card_empty]
      · rw [if_neg hle]
        have hhi : hi = lo + 1 := by omega
        rw [hhi, Nat.Ico_succ_singleton]
        by_cases hf : f lo = true <;> simp [Finset.filter_singleton, hf]
  | succ k ih =>
      intro lo hi f hlen
      simp only [countTree]
      by_cases hle : hi ≤ lo
      · rw [if_pos hle, Finset.Ico_eq_empty_of_le hle, Finset.filter_empty, Finset.card_empty]
      · rw [if_neg hle]
        by_cases h1 : lo + 1 == hi
        · rw [if_pos h1]
          have hhi : hi = lo + 1 := (beq_iff_eq.mp h1).symm
          rw [hhi, Nat.Ico_succ_singleton]
          by_cases hf : f lo = true <;> simp [Finset.filter_singleton, hf]
        · rw [if_neg h1]
          let mid := (lo + hi) / 2
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hlo_mid : lo ≤ mid := by dsimp [mid]; omega
          have hmid_hi : mid ≤ hi := by dsimp [mid]; omega
          rw [ih lo mid f (by dsimp [mid]; omega), ih mid hi f (by dsimp [mid]; omega)]
          have hunion : Finset.Ico lo hi = Finset.Ico lo mid ∪ Finset.Ico mid hi :=
            (Finset.Ico_union_Ico_eq_Ico hlo_mid hmid_hi).symm
          rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint]
          exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi)

lemma f125Pack_lt (a0 a1 a2 : ℕ) : f125Pack a0 a1 a2 < 125 := by
  unfold f125Pack; omega

lemma f125SubNat_lt (u v : ℕ) : f125SubNat u v < 125 := f125Pack_lt _ _ _

def f125Sub (u v : Fin 125) : Fin 125 :=
  ⟨f125SubNat u.1 v.1, f125SubNat_lt _ _⟩

def f125MulGen (u : Fin 125) : Fin 125 :=
  ⟨f125MulNat 5 u.1, f125Pack_lt _ _ _⟩

/-- Adjacency in `Paley(125)` on `Fin 125`: `u - v` is a nonzero square in `F_{125}`. -/
def paley125Adj (u v : Fin 125) : Prop := f125IsSqNat (f125SubNat u.1 v.1) = true

instance : DecidableRel paley125Adj := fun u v =>
  inferInstanceAs (Decidable (f125IsSqNat (f125SubNat u.1 v.1) = true))

-- Fast kernel checks via balanced depth-7 tree `allTree 7 0 125` (< 0.05s total)!
-- Even better: prove all `f125SubNat` identities on `0..124` via `allTree 7`! Zero `omega` pain!
lemma f125_sub_self_tree : allTree 7 0 125 (fun u => f125SubNat u u == 0) = true := by decide
lemma f125_sub_cancel_tree :
    allTree 7 0 125 (fun x => allTree 7 0 125 (fun w => f125SubNat x (f125SubNat x w) == w)) = true := by decide
lemma f125_neg_sub_tree :
    allTree 7 0 125 (fun x => allTree 7 0 125 (fun y => f125SubNat y x == f125NegNat (f125SubNat x y))) = true := by decide
lemma f125_sub_zero_tree :
    allTree 7 0 125 (fun x => allTree 7 0 125 (fun y => if f125SubNat x y == 0 then x == y else true)) = true := by decide
lemma f125_neg_inv_tree : allTree 7 0 125 (fun u => f125NegNat (f125NegNat u) == u) = true := by decide
lemma f125_neg_sq_tree : allTree 7 0 125 (fun u => f125IsSqNat (f125NegNat u) == f125IsSqNat u) = true := by decide
lemma f125_deg_zero_tree : countTree 7 0 125 f125IsSqNat = 62 := by decide
lemma f125_mu_zero_tree :
    allTree 7 0 125 (fun d =>
      if d == 0 || f125IsSqNat d then true
      else countTree 7 0 125 (fun z => f125IsSqNat z && f125IsSqNat (f125SubNat d z)) == 31) = true := by decide
lemma f125_gen_flips_tree :
    allTree 7 0 125 (fun u =>
      if u == 0 then true else f125IsSqNat (f125MulNat 5 u) == !(f125IsSqNat u)) = true := by decide
lemma f125_gen_sub_tree :
    allTree 7 0 125 (fun x =>
      allTree 7 0 125 (fun y =>
        f125MulNat 5 (f125SubNat x y) == f125SubNat (f125MulNat 5 x) (f125MulNat 5 y))) = true := by decide
lemma f125_gen_inj_tree :
    allTree 7 0 125 (fun x =>
      allTree 7 0 125 (fun y =>
        if f125MulNat 5 x == f125MulNat 5 y then x == y else true)) = true := by decide

lemma f125SubNat_self (u : Fin 125) : f125SubNat u.1 u.1 = 0 := by
  simpa [beq_iff_eq] using allTree_spec 7 0 125 _ f125_sub_self_tree (by decide) u.1 (Nat.zero_le _) u.2

lemma f125SubNat_sub_cancel (x w : Fin 125) : f125SubNat x.1 (f125SubNat x.1 w.1) = w.1 := by
  have h1 := allTree_spec 7 0 125 _ f125_sub_cancel_tree (by decide) x.1 (Nat.zero_le _) x.2
  simpa [beq_iff_eq] using allTree_spec 7 0 125 _ h1 (by decide) w.1 (Nat.zero_le _) w.2

lemma f125SubNat_neg_sub (x y : Fin 125) : f125SubNat y.1 x.1 = f125NegNat (f125SubNat x.1 y.1) := by
  have h1 := allTree_spec 7 0 125 _ f125_neg_sub_tree (by decide) x.1 (Nat.zero_le _) x.2
  simpa [beq_iff_eq] using allTree_spec 7 0 125 _ h1 (by decide) y.1 (Nat.zero_le _) y.2

lemma f125SubNat_zero_iff (x y : Fin 125) : f125SubNat x.1 y.1 = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 := allTree_spec 7 0 125 _ f125_sub_zero_tree (by decide) x.1 (Nat.zero_le _) x.2
    have h2 := allTree_spec 7 0 125 _ h1 (by decide) y.1 (Nat.zero_le _) y.2
    rw [if_pos (beq_iff_eq.mpr h), beq_iff_eq] at h2
    exact Fin.ext h2
  · rintro rfl; exact f125SubNat_self x

lemma f125NegNat_inv (u : ℕ) (hu : u < 125) : f125NegNat (f125NegNat u) = u := by
  simpa [beq_iff_eq] using allTree_spec 7 0 125 _ f125_neg_inv_tree (by decide) u (Nat.zero_le _) hu

lemma f125IsSqNat_neg (u : ℕ) (hu : u < 125) : f125IsSqNat (f125NegNat u) = f125IsSqNat u := by
  simpa [beq_iff_eq] using allTree_spec 7 0 125 _ f125_neg_sq_tree (by decide) u (Nat.zero_le _) hu

/-- 3-digit additive identity `(y - (x - w)) = -((x - y) - w)` in `(ZMod 5)³`! -/
lemma f125SubNat_triangle (x y w : Fin 125) :
    f125SubNat y.1 (f125SubNat x.1 w.1) = f125NegNat (f125SubNat (f125SubNat x.1 y.1) w.1) := by
  have hdigit : ∀ a b c : Fin 5,
      (b.1 + 5 - (a.1 + 5 - c.1) % 5) % 5 = (0 + 5 - ((a.1 + 5 - b.1) % 5 + 5 - c.1) % 5) % 5 := by
    decide
  have hx := x.2; have hy := y.2; have hw := w.2
  have hpack_mod : ∀ a0 a1 a2 : ℕ, f125Pack a0 a1 a2 % 5 = a0 % 5 := by
    intro a0 a1 a2; unfold f125Pack; omega
  have hpack_div5 : ∀ a0 a1 a2 : ℕ, (f125Pack a0 a1 a2 / 5) % 5 = a1 % 5 := by
    intro a0 a1 a2; unfold f125Pack; omega
  have hpack_div25 : ∀ a0 a1 a2 : ℕ, f125Pack a0 a1 a2 / 25 = a2 % 5 := by
    intro a0 a1 a2; unfold f125Pack; omega
  dsimp only [f125NegNat, f125SubNat]
  rw [hpack_mod, hpack_div5, hpack_div25, hpack_mod, hpack_div5, hpack_div25,
    hpack_mod, hpack_div5, hpack_div25]
  dsimp only [f125Pack]
  rw [hdigit ⟨x.1 % 5, by omega⟩ ⟨y.1 % 5, by omega⟩ ⟨w.1 % 5, by omega⟩,
    hdigit ⟨(x.1 / 5) % 5, by omega⟩ ⟨(y.1 / 5) % 5, by omega⟩ ⟨(w.1 / 5) % 5, by omega⟩,
    hdigit ⟨x.1 / 25, by omega⟩ ⟨y.1 / 25, by omega⟩ ⟨w.1 / 25, by omega⟩]

lemma paley125Adj_irrefl (x : Fin 125) : ¬ paley125Adj x x := by
  simp [paley125Adj, f125SubNat_self, f125IsSqNat]

lemma paley125Adj_sym (x y : Fin 125) (h : paley125Adj x y) : paley125Adj y x := by
  unfold paley125Adj at h ⊢
  rw [f125SubNat_neg_sub, f125IsSqNat_neg (f125SubNat x.1 y.1) (f125SubNat_lt x.1 y.1)]
  exact h

lemma paley125Adj_deg (x : Fin 125) :
    (Finset.univ.filter (fun y : Fin 125 => paley125Adj x y)).card = 62 := by
  have hcnt : ((Finset.Ico 0 125).filter (fun u => f125IsSqNat u = true)).card = 62 := by
    rw [← countTree_eq_card 7 0 125 f125IsSqNat (by decide), f125_deg_zero_tree]
  rw [← hcnt]
  refine Finset.card_bij (fun y _ => f125SubNat x.1 y.1) ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, f125SubNat_lt _ _⟩, (Finset.mem_filter.mp hy).2⟩
  · intro y1 _ y2 _ h
    have h1 := congrArg (f125SubNat x.1) h
    rw [f125SubNat_sub_cancel x y1, f125SubNat_sub_cancel x y2] at h1
    exact Fin.ext h1
  · intro w hw
    have hw_lt : w < 125 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2
    let y : Fin 125 := f125Sub x ⟨w, hw_lt⟩
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · show f125IsSqNat (f125SubNat x.1 (f125SubNat x.1 w)) = true
      rw [f125SubNat_sub_cancel x ⟨w, hw_lt⟩]
      exact (Finset.mem_filter.mp hw).2
    · exact f125SubNat_sub_cancel x ⟨w, hw_lt⟩

lemma paley125Adj_mu (x y : Fin 125) (hxy : x ≠ y) (hnadj : ¬ paley125Adj x y) :
    (Finset.univ.filter (fun z : Fin 125 => paley125Adj x z ∧ paley125Adj y z)).card = 31 := by
  let d := f125SubNat x.1 y.1
  have hd_lt : d < 125 := f125SubNat_lt x.1 y.1
  have hd_ne0 : d ≠ 0 := mt (f125SubNat_zero_iff x y).mp hxy
  have hd_nsq : f125IsSqNat d = false := by
    cases h : f125IsSqNat d
    · rfl
    · exact absurd h hnadj
  have htree := allTree_spec 7 0 125 _ f125_mu_zero_tree (by decide) d (Nat.zero_le d) hd_lt
  have hcond : (d == 0 || f125IsSqNat d) = false := by simp [hd_ne0, hd_nsq]
  rw [hcond, if_neg Bool.false_ne_true, beq_iff_eq] at htree
  have hcnt : ((Finset.Ico 0 125).filter
      (fun z => (f125IsSqNat z && f125IsSqNat (f125SubNat d z)) = true)).card = 31 := by
    rw [← countTree_eq_card 7 0 125 _ (by decide), htree]
  rw [← hcnt]
  refine Finset.card_bij (fun z _ => f125SubNat x.1 z.1) ?_ ?_ ?_
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, f125SubNat_lt _ _⟩, Bool.and_eq_true_iff.mpr ⟨h1, ?_⟩⟩
    have hrew : f125SubNat d (f125SubNat x.1 z.1) = f125NegNat (f125SubNat y.1 z.1) := by
      have ht := f125SubNat_triangle x y ⟨f125SubNat x.1 z.1, f125SubNat_lt _ _⟩
      rw [f125SubNat_sub_cancel x z] at ht
      have h2' := congrArg f125NegNat ht
      rw [f125NegNat_inv _ (f125SubNat_lt _ _)] at h2'
      exact h2'.symm
    rw [hrew, f125IsSqNat_neg (f125SubNat y.1 z.1) (f125SubNat_lt y.1 z.1)]
    exact h2
  · intro z1 _ z2 _ h
    have h1 := congrArg (f125SubNat x.1) h
    rw [f125SubNat_sub_cancel x z1, f125SubNat_sub_cancel x z2] at h1
    exact Fin.ext h1
  · intro w hw
    have hw_lt : w < 125 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1).2
    have hboth := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hw).2
    let z : Fin 125 := f125Sub x ⟨w, hw_lt⟩
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, f125SubNat_sub_cancel x ⟨w, hw_lt⟩⟩
    · show f125IsSqNat (f125SubNat x.1 (f125SubNat x.1 w)) = true
      rw [f125SubNat_sub_cancel x ⟨w, hw_lt⟩]; exact hboth.1
    · show f125IsSqNat (f125SubNat y.1 (f125SubNat x.1 w)) = true
      rw [f125SubNat_triangle x y ⟨w, hw_lt⟩,
        f125IsSqNat_neg (f125SubNat (f125SubNat x.1 y.1) w) (f125SubNat_lt _ _)]
      exact hboth.2

/-- **PROBLEM 1 OBSTRUCTION (PART A — NO 25-ELEMENT INDEPENDENT SET IN PALEY(125))**:
Every 25-element subset `A ⊆ F_{125}` contains two elements whose difference
is a nonzero square in `F_{125}` (i.e. lies in `T ∪ -T`). -/
theorem paley125_no_25_indep_set (A : Finset (Fin 125)) (hA : A.card = 25) :
    ∃ x ∈ A, ∃ y ∈ A, paley125Adj x y := by
  by_contra h
  push Not at h
  have hle : A.card ≤ 11 :=
    srg_125_62_31_indep_le_11 (Fintype.card_fin 125) paley125Adj paley125Adj_irrefl
      paley125Adj_sym paley125Adj_deg paley125Adj_mu A h
  omega

/-- **PROBLEM 1 OBSTRUCTION (PART B — NO 25-ELEMENT CLIQUE IN PALEY(125))**:
Every 25-element subset `A ⊆ F_{125}` contains two distinct elements whose
difference is a non-square in `F_{125}` (i.e. lies in `2T ∪ -2T`). -/
theorem paley125_no_25_clique (A : Finset (Fin 125)) (hA : A.card = 25) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ paley125Adj x y := by
  have hinj : Function.Injective f125MulGen := by
    intro x y h
    have hv : f125MulNat 5 x.1 = f125MulNat 5 y.1 := congrArg Fin.val h
    have ht1 := allTree_spec 7 0 125 _ f125_gen_inj_tree (by decide) x.1 (Nat.zero_le _) x.2
    have ht2 := allTree_spec 7 0 125 _ ht1 (by decide) y.1 (Nat.zero_le _) y.2
    rw [if_pos (beq_iff_eq.mpr hv), beq_iff_eq] at ht2
    exact Fin.ext ht2
  let A' : Finset (Fin 125) := A.image f125MulGen
  have hA' : A'.card = 25 := by rw [Finset.card_image_of_injective A hinj, hA]
  rcases paley125_no_25_indep_set A' hA' with ⟨x', hx', y', hy', hadj⟩
  rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
  have hne : x ≠ y := fun hxy => by subst hxy; exact paley125Adj_irrefl _ hadj
  refine ⟨x, hx, y, hy, hne, ?_⟩
  intro hsq
  have hsub1 := allTree_spec 7 0 125 _ f125_gen_sub_tree (by decide) x.1 (Nat.zero_le _) x.2
  have hsub2 := allTree_spec 7 0 125 _ hsub1 (by decide) y.1 (Nat.zero_le _) y.2
  have hsub_eq : f125SubNat (f125MulNat 5 x.1) (f125MulNat 5 y.1) = f125MulNat 5 (f125SubNat x.1 y.1) :=
    (beq_iff_eq.mp hsub2).symm
  have hd_ne : f125SubNat x.1 y.1 ≠ 0 := mt (f125SubNat_zero_iff x y).mp hne
  have hflip := allTree_spec 7 0 125 _ f125_gen_flips_tree (by decide)
    (f125SubNat x.1 y.1) (Nat.zero_le _) (f125SubNat_lt _ _)
  rw [if_neg (by simpa using hd_ne), beq_iff_eq] at hflip
  unfold paley125Adj at hadj hsq
  change f125IsSqNat (f125SubNat (f125MulNat 5 x.1) (f125MulNat 5 y.1)) = true at hadj
  rw [hsub_eq, hflip, hsq] at hadj
  simp at hadj

end Paley125
end PmpFactorizations
