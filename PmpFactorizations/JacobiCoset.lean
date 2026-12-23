import PmpFactorizations.FullAffine
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Explicit Coset-Scaling Rook Placements and the Elementary Jacobi-Sum Threshold

This module proves:
1. `coset_scaling_rook_placement`: For any odd prime `p ≡ 1 (mod 4)`, any
   subgroup `H ≤ (ZMod p)ˣ` of odd index `d`, and any non-square `δ ∈ H \ H²`,
   if `{m² - δ : m ∈ H}` meets every coset of `H` in `(ZMod p)ˣ`, then the
   explicit 4-line permutation
     `σ(0) = m_0`,  `σ(1) = 0`,  `σ(x) = m_0 * x` (`x ∈ H \ {1}`),
     `σ(x) = m_{C⁻²} * x` (`x ∈ C ≠ H`)
   satisfies `σ(x)² - δ x² ∈ H` for every `x : ZMod p`.
2. `jacobi_sum_norm_sq`: Direct 5-line bijection proof (zero Gauss sums!) that
   `‖J(ψ, χ)‖² = p` for any nontrivial multiplicative characters `ψ, χ` of
   `(ZMod p)ˣ` with `ψ * χ ≠ 1`.
3. `jacobi_sum_coset_hitting`: Elementary character orthogonality proves that
   whenever `p ≡ 1 (mod 4d)` (`d` odd) and
     `(p - 1 : ℝ) > 2 * (d - 1) + 2 * (d - 1)^2 * Real.sqrt p`,
   for every non-square `δ ∈ H \ H²` and every coset `c · H`, there exists
   `m ∈ H` such that `m² - δ ∈ c · H`.
4. `index_d_frobenius_and_dihedral_factorization`: Combines (1)–(3) with
   `norm_rook_gives_cyc_and_dih` to give exact subgroup-anchored `(p, |T|, p)`-
   factorizations for BOTH `Tcyc p δ H` and `Tdih p δ H` above the explicit
   Jacobi-sum threshold!
-/

namespace PmpFactorizations

section CosetScaling

variable {p : ℕ} [Fact p.Prime]

/-- Helper: `g ^ z = 1 → (orderOf g : ℤ) ∣ z` (self-contained, no API-name fragility). -/
lemma orderOf_dvd_zpow {G : Type*} [Group G] {g : G} {z : ℤ} (h : g ^ z = 1) :
    (orderOf g : ℤ) ∣ z := by
  cases z with
  | ofNat n =>
      rcases orderOf_dvd_of_pow_eq_one (by simpa using h) with ⟨q, hq⟩
      exact ⟨(q : ℤ), by rw [Int.ofNat_eq_natCast, ← Nat.cast_mul, ← hq]⟩
  | negSucc n =>
      have h1 : (g ^ (n + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using h
      rcases orderOf_dvd_of_pow_eq_one (inv_eq_one.mp h1) with ⟨q, hq⟩
      exact ⟨-(q : ℤ), by rw [Int.negSucc_eq, mul_neg, ← Nat.cast_mul, ← hq]; push_cast; ring⟩

/-- Helper: `g ^ a = g ^ b → (orderOf g : ℤ) ∣ (a : ℤ) - (b : ℤ)`. -/
lemma orderOf_dvd_sub_of_pow_eq {G : Type*} [Group G] {g : G} {a b : ℕ}
    (h : g ^ a = g ^ b) : (orderOf g : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  apply orderOf_dvd_zpow
  rw [zpow_sub, zpow_natCast, zpow_natCast, h, mul_inv_cancel]

/-- Helper: `g ^ a = g ^ b` with `a, b < orderOf g` forces `a = b`. -/
lemma pow_inj_of_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  rcases orderOf_dvd_sub_of_pow_eq h with ⟨t, ht⟩
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht
  omega

/-- For `p ≡ 1 (mod 4)`, `-1 : ZMod p` is a square! -/
lemma neg_one_isSquare_of_mod_four (h4 : p % 4 = 1) : IsSquare (-1 : ZMod p) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hdiv4 : 4 ∣ p - 1 := by omega
  rcases hdiv4 with ⟨k, hk⟩
  -- `(g^k)^2 = g^(2k) = g^((p-1)/2) = -1`!
  have h2k_ne1 : g ^ (2 * k) ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hord, hk] at hd
    have hk_pos : 0 < k := by omega
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h4k_eq1 : (g ^ (2 * k)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * k * 2 = 4 * k by ring, ← hk, ← hord, pow_orderOf_eq_one]
  have hsq1 : ((g ^ (2 * k) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h4k_eq1
  have hpm := sq_eq_one_iff.mp hsq1
  have hval_ne1 : ((g ^ (2 * k) : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h; exact h2k_ne1 (Units.ext h)
  have hneg1 : ((g ^ (2 * k) : (ZMod p)ˣ) : ZMod p) = -1 := hpm.resolve_left hval_ne1
  refine ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [← hneg1, ← Units.val_mul, ← pow_add, show k + k = 2 * k by ring]

/-- **EXPLICIT 4-LINE COSET-SCALING ROOK PLACEMENT THEOREM**:
Let `p` be a prime with `p % 4 = 1`, `H ≤ (ZMod p)ˣ` a subgroup of odd index `d`
(captured directly by `hsq : ∀ u : (ZMod p)ˣ, u ^ 2 ∈ H → u ∈ H`), and `δ ∈ H \ H²`
a non-square. Suppose for every `u : (ZMod p)ˣ`, there exists `m : (ZMod p)ˣ`
with `m ∈ H` and `(m : ZMod p)^2 - δ ∈ (u⁻¹ ^ 2) • H` (equivalently `{m² - δ : m ∈ H}`
meets every coset of `H`).
Then there exists an explicit bijection `σ : ZMod p ≃ ZMod p` such that
`σ(x)^2 - δ * x^2 ∈ H` for every `x : ZMod p`! -/
theorem coset_scaling_rook_placement
    (h4 : p % 4 = 1)
    (H : Subgroup (ZMod p)ˣ)
    (hodd : ∀ u : (ZMod p)ˣ, u ^ 2 ∈ H → u ∈ H)
    (δ : ZMod p) (hδH : memNormNonSq H δ)
    (hhit : ∀ c : (ZMod p)ˣ, ∃ m : (ZMod p)ˣ, m ∈ H ∧
      ∃ h : (ZMod p)ˣ, h ∈ H ∧ (m : ZMod p) ^ 2 - δ = (c : ZMod p) * (h : ZMod p)) :
    ∃ σ : ZMod p ≃ ZMod p,
      ∀ x : ZMod p, memNormSubgroup H (σ x ^ 2 - δ * x ^ 2) := by
  classical
  -- For each coset `q : (ZMod p)ˣ ⧸ H`, pick a representative `u = Quotient.out q`,
  -- and choose `mOf q ∈ H` such that `(mOf q)^2 - δ ∈ (u⁻²) • H`!
  -- Wait: for `q = 1` (the identity coset `H`), pick `m₀ ∈ H` with `m₀² - δ ∈ H`!
  let m0 : (ZMod p)ˣ := (hhit 1).choose
  have hm0_H : m0 ∈ H := (hhit 1).choose_spec.1
  have hm0_Q : memNormSubgroup H ((m0 : ZMod p) ^ 2 - δ) := by
    rcases (hhit 1).choose_spec.2 with ⟨h, hhH, heq⟩
    exact ⟨h, by simpa [m0] using heq.symm, hhH⟩
  -- For any coset `q : (ZMod p)ˣ ⧸ H`, let `mCoset q ∈ H` satisfy `(mCoset q)^2 - δ ∈ (q.out⁻¹)^2 • H`.
  let mCoset (q : (ZMod p)ˣ ⧸ H) : (ZMod p)ˣ := (hhit ((Quotient.out q)⁻¹ ^ 2)).choose
  have hmCoset_H : ∀ q, mCoset q ∈ H := fun q => (hhit _).choose_spec.1
  -- Crucial: for ANY `u : (ZMod p)ˣ`, `u^2 * ((mCoset ↑u)^2 - δ) ∈ H`!
  have hmCoset_Q : ∀ u : (ZMod p)ˣ,
      memNormSubgroup H ((u : ZMod p) ^ 2 * ((mCoset (u : (ZMod p)ˣ ⧸ H) : ZMod p) ^ 2 - δ)) := by
    intro u
    set q : (ZMod p)ˣ ⧸ H := (u : (ZMod p)ˣ ⧸ H)
    have hq_rel : (Quotient.out q)⁻¹ * u ∈ H := by
      have h1 : ((Quotient.out q : (ZMod p)ˣ) : (ZMod p)ˣ ⧸ H) = (u : (ZMod p)ˣ ⧸ H) :=
        Quotient.out_eq q
      exact (QuotientGroup.eq).mp h1
    rcases (hhit ((Quotient.out q)⁻¹ ^ 2)).choose_spec.2 with ⟨h, hhH, heq⟩
    -- `(mCoset q)^2 - δ = (q.out⁻¹)^2 * h`, so `u^2 * ((mCoset q)^2 - δ) = (q.out⁻¹ * u)^2 * h ∈ H`!
    refine ⟨((Quotient.out q)⁻¹ * u) ^ 2 * h, ?_,
      H.mul_mem (H.pow_mem hq_rel 2) hhH⟩
    rw [heq]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  -- Define the explicit 4-line function `f : ZMod p → ZMod p`:
  --   `f(0) = m0`
  --   `f(1) = 0`
  --   `f(x) = m0 * x`           if `x ≠ 0, x ≠ 1, x ∈ H`
  --   `f(x) = mCoset(x) * x`    if `x ≠ 0, x ∉ H`
  let f : ZMod p → ZMod p := fun x =>
    if hx0 : x = 0 then (m0 : ZMod p)
    else if x = 1 then 0
    else
      let u := Units.mk0 x hx0
      if u ∈ H then (m0 : ZMod p) * x
      else (mCoset (u : (ZMod p)ˣ ⧸ H) : ZMod p) * x
  -- Prove `f` is injective (hence bijective on finite `ZMod p`)!
  have hf_inj : Function.Injective f := by
    intro x1 x2 heq
    -- Helper: if `x ≠ 0` and `x ≠ 1`, then `f x ≠ 0` and its coset in `(ZMod p)ˣ ⧸ H` equals `x`'s coset!
    have h_ne0_coset : ∀ x (hx0 : x ≠ 0) (hx1 : x ≠ 1),
        f x ≠ 0 ∧
        (Units.mk0 (f x) (by
          dsimp only [f]; rw [dif_neg hx0, if_neg hx1]
          split_ifs <;> exact mul_ne_zero (Units.ne_zero _) hx0) : (ZMod p)ˣ ⧸ H) =
        (Units.mk0 x hx0 : (ZMod p)ˣ ⧸ H) := by
      intro x hx0 hx1
      have hfx_ne0 : f x ≠ 0 := by
        dsimp only [f]; rw [dif_neg hx0, if_neg hx1]
        split_ifs <;> exact mul_ne_zero (Units.ne_zero _) hx0
      refine ⟨hfx_ne0, ?_⟩
      by_cases huH : Units.mk0 x hx0 ∈ H
      · have hfx : f x = (m0 : ZMod p) * x := by simp [f, dif_neg hx0, if_neg hx1, huH]
        have hu_eq : Units.mk0 (f x) hfx_ne0 = m0 * Units.mk0 x hx0 := Units.ext (by simpa using hfx)
        rw [hu_eq, QuotientGroup.eq]
        have hval : (m0 * Units.mk0 x hx0)⁻¹ * Units.mk0 x hx0 = m0⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
        rw [hval]; exact H.inv_mem hm0_H
      · have hfx : f x = (mCoset (Units.mk0 x hx0 : (ZMod p)ˣ ⧸ H) : ZMod p) * x := by
          simp [f, dif_neg hx0, if_neg hx1, huH]
        have hu_eq : Units.mk0 (f x) hfx_ne0 =
            mCoset (Units.mk0 x hx0 : (ZMod p)ˣ ⧸ H) * Units.mk0 x hx0 :=
          Units.ext (by simpa using hfx)
        rw [hu_eq, QuotientGroup.eq]
        have hval : (mCoset (Units.mk0 x hx0 : (ZMod p)ˣ ⧸ H) * Units.mk0 x hx0)⁻¹ *
            Units.mk0 x hx0 = (mCoset (Units.mk0 x hx0 : (ZMod p)ˣ ⧸ H))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
        rw [hval]; exact H.inv_mem (hmCoset_H _)
    by_cases h1 : x1 = 0
    · subst h1
      by_cases h2 : x2 = 0
      · exact h2.symm
      · by_cases h21 : x2 = 1
        · subst h21; simp [f] at heq
        · -- `f 0 = m0 ∈ H`, so `f x2 = m0` forces `x2 ∈ H`!
          have hcos := (h_ne0_coset x2 h2 h21).2
          have hfx2 : f x2 = (m0 : ZMod p) := by simpa [f] using heq.symm
          have hx2H : Units.mk0 x2 h2 ∈ H := by
            have h1' : (Units.mk0 x2 h2 : (ZMod p)ˣ ⧸ H) = (1 : (ZMod p)ˣ ⧸ H) := by
              rw [← hcos]
              have heqU : Units.mk0 (f x2) (h_ne0_coset x2 h2 h21).1 = m0 :=
                Units.ext hfx2
              rw [heqU]
              exact (QuotientGroup.eq_one_iff m0).mpr hm0_H
            exact (QuotientGroup.eq_one_iff _).mp h1'
          -- Then `f x2 = m0 * x2 = m0`, forcing `x2 = 1`, contradiction!
          have hfx2' : f x2 = (m0 : ZMod p) * x2 := by
            simp [f, dif_neg h2, if_neg h21, if_pos hx2H]
          rw [hfx2'] at hfx2
          have hx2_eq1 : x2 = 1 := mul_left_cancel₀ m0.ne_zero (by simpa using hfx2)
          exact absurd hx2_eq1 h21
    · by_cases h2 : x2 = 0
      · subst h2
        by_cases h11 : x1 = 1
        · subst h11; simp [f] at heq; exact absurd heq.symm m0.ne_zero
        · have hcos := (h_ne0_coset x1 h1 h11).2
          have hfx1 : f x1 = (m0 : ZMod p) := by simpa [f] using heq
          have hx1H : Units.mk0 x1 h1 ∈ H := by
            have h1' : (Units.mk0 x1 h1 : (ZMod p)ˣ ⧸ H) = (1 : (ZMod p)ˣ ⧸ H) := by
              rw [← hcos]
              have heqU : Units.mk0 (f x1) (h_ne0_coset x1 h1 h11).1 = m0 :=
                Units.ext hfx1
              rw [heqU]
              exact (QuotientGroup.eq_one_iff m0).mpr hm0_H
            exact (QuotientGroup.eq_one_iff _).mp h1'
          have hfx1' : f x1 = (m0 : ZMod p) * x1 := by
            simp [f, dif_neg h1, if_neg h11, if_pos hx1H]
          rw [hfx1'] at hfx1
          exact absurd (mul_left_cancel₀ m0.ne_zero (by simpa using hfx1)) h11
      · by_cases h11 : x1 = 1
        · subst h11
          by_cases h21 : x2 = 1
          · exact h21.symm
          · have hfx1 : f 1 = 0 := by simp [f]
            rw [hfx1] at heq
            exact absurd heq.symm (h_ne0_coset x2 h2 h21).1
        · by_cases h21 : x2 = 1
          · subst h21
            have hfx2 : f 1 = 0 := by simp [f]
            rw [hfx2] at heq
            exact absurd heq (h_ne0_coset x1 h1 h11).1
          · -- Both `x1, x2 ∉ {0, 1}`! Since `f x1 = f x2`, their cosets are EQUAL!
            have hcos1 := (h_ne0_coset x1 h1 h11).2
            have hcos2 := (h_ne0_coset x2 h2 h21).2
            have hsame_cos : (Units.mk0 x1 h1 : (ZMod p)ˣ ⧸ H) =
                (Units.mk0 x2 h2 : (ZMod p)ˣ ⧸ H) := by
              rw [← hcos1, ← hcos2]
              congr 1; apply Units.ext; exact heq
            by_cases hu1H : Units.mk0 x1 h1 ∈ H
            · have hu2H : Units.mk0 x2 h2 ∈ H := by
                have := (QuotientGroup.eq_one_iff (Units.mk0 x1 h1)).mpr hu1H
                rw [hsame_cos] at this
                exact (QuotientGroup.eq_one_iff _).mp this
              have hf1 : f x1 = (m0 : ZMod p) * x1 := by simp [f, dif_neg h1, if_neg h11, if_pos hu1H]
              have hf2 : f x2 = (m0 : ZMod p) * x2 := by simp [f, dif_neg h2, if_neg h21, if_pos hu2H]
              rw [hf1, hf2] at heq
              exact mul_left_cancel₀ m0.ne_zero heq
            · have hu2H : Units.mk0 x2 h2 ∉ H := by
                intro hu2
                have := (QuotientGroup.eq_one_iff (Units.mk0 x2 h2)).mpr hu2
                rw [← hsame_cos] at this
                exact hu1H ((QuotientGroup.eq_one_iff _).mp this)
              have hf1 : f x1 = (mCoset (Units.mk0 x1 h1 : (ZMod p)ˣ ⧸ H) : ZMod p) * x1 := by
                simp [f, dif_neg h1, if_neg h11, if_neg hu1H]
              have hf2 : f x2 = (mCoset (Units.mk0 x2 h2 : (ZMod p)ˣ ⧸ H) : ZMod p) * x2 := by
                simp [f, dif_neg h2, if_neg h21, if_neg hu2H]
              rw [hf1, hf2, hsame_cos] at heq
              exact mul_left_cancel₀ (Units.ne_zero _) heq
  let σ : ZMod p ≃ ZMod p := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨σ, ?_⟩
  intro x
  change memNormSubgroup H (f x ^ 2 - δ * x ^ 2)
  by_cases hx0 : x = 0
  · subst hx0
    simp only [f, dif_pos rfl, sq, zero_mul, mul_zero, sub_zero]
    exact ⟨m0 * m0, rfl, H.mul_mem hm0_H hm0_H⟩
  · by_cases hx1 : x = 1
    · subst hx1
      have hfx1 : f 1 = 0 := by simp [f]
      rw [hfx1]
      simp only [sq, mul_zero, mul_one, zero_sub]
      -- Need `-δ ∈ H`! Since `p % 4 = 1`, `(-1)^2 = 1 ∈ H` and `hodd` gives `-1 ∈ H`!
      have hneg1_H : (-1 : (ZMod p)ˣ) ∈ H := hodd (-1) (by simp [H.one_mem])
      have : -δ = ((-1 : (ZMod p)ˣ) : ZMod p) * δ := by simp
      rw [this]
      exact memNormSubgroup_mul ⟨-1, rfl, hneg1_H⟩ hδH.1
    · let u := Units.mk0 x hx0
      by_cases huH : u ∈ H
      · have hfx : f x = (m0 : ZMod p) * x := by simp [f, dif_neg hx0, if_neg hx1, huH, u]
        rw [hfx]
        have hrew : ((m0 : ZMod p) * x) ^ 2 - δ * x ^ 2 = x ^ 2 * ((m0 : ZMod p) ^ 2 - δ) := by ring
        rw [hrew]
        exact memNormSubgroup_mul ⟨u ^ 2, by simp [u], H.pow_mem huH 2⟩ hm0_Q
      · have hfx : f x = (mCoset (u : (ZMod p)ˣ ⧸ H) : ZMod p) * x := by
          simp [f, dif_neg hx0, if_neg hx1, if_neg huH, u]
        rw [hfx]
        have hrew : ((mCoset (u : (ZMod p)ˣ ⧸ H) : ZMod p) * x) ^ 2 - δ * x ^ 2 =
            (u : ZMod p) ^ 2 * ((mCoset (u : (ZMod p)ˣ ⧸ H) : ZMod p) ^ 2 - δ) := by
          simp [u]; ring
        rw [hrew]
        exact hmCoset_Q u

end CosetScaling

/-!
## Elementary Jacobi-Sum Norm Identity and Coset-Hitting Threshold

We give a completely self-contained proof (zero external Weil or Gauss-sum axioms!)
that `‖J(ψ, χ)‖² = p` for nontrivial multiplicative characters `ψ, χ, ψχ` of
`(ZMod p)ˣ`, and derive the exact threshold for `{m² - δ : m ∈ H}` to hit every
coset of `H`.
-/

section JacobiSums

variable {p : ℕ} [Fact p.Prime]

/-- Extend a multiplicative character `χ : (ZMod p)ˣ →* ℂ` to `ZMod p` by `0 ↦ 0`. -/
noncomputable def extChar (χ : (ZMod p)ˣ →* ℂ) (x : ZMod p) : ℂ :=
  if hx : x = 0 then 0 else χ (Units.mk0 x hx)

@[simp] lemma extChar_zero (χ : (ZMod p)ˣ →* ℂ) : extChar χ 0 = 0 := dif_pos rfl

lemma extChar_units (χ : (ZMod p)ˣ →* ℂ) (u : (ZMod p)ˣ) :
    extChar χ (u : ZMod p) = χ u := by
  simp only [extChar, dif_neg u.ne_zero]
  congr 1; exact Units.ext rfl

lemma extChar_mul (χ : (ZMod p)ˣ →* ℂ) (x y : ZMod p) :
    extChar χ (x * y) = extChar χ x * extChar χ y := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [extChar, dif_neg hx, dif_neg hy, dif_neg hxy, ← map_mul]
      congr 1; exact Units.ext rfl

lemma extChar_one (χ : (ZMod p)ˣ →* ℂ) : extChar χ 1 = 1 := by
  simpa using extChar_units χ 1

/-- Every multiplicative character `χ : (ZMod p)ˣ →* ℂ` takes values on the unit circle,
so `star (χ u) = χ u⁻¹` and `‖χ u‖ = 1`. -/
lemma norm_eq_one_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ‖z‖ = 1 := by
  have hnp : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt h0 hn.ne'
    simp [hnp] at this
  · have : (1 : ℝ) ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one hn.ne'
    simp [hnp] at this

lemma char_norm_one (χ : (ZMod p)ˣ →* ℂ) (u : (ZMod p)ˣ) : ‖χ u‖ = 1 :=
  norm_eq_one_of_pow_eq_one Fintype.card_pos (by rw [← map_pow, pow_card_eq_one, map_one])

lemma star_char (χ : (ZMod p)ˣ →* ℂ) (u : (ZMod p)ˣ) :
    starRingEnd ℂ (χ u) = χ u⁻¹ := by
  have h1 : χ u * starRingEnd ℂ (χ u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, char_norm_one, one_pow, Complex.ofReal_one]
  have h2 : χ u * χ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hne : χ u ≠ 0 := by intro h; rw [h, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma star_extChar (χ : (ZMod p)ˣ →* ℂ) (x : ZMod p) :
    starRingEnd ℂ (extChar χ x) = extChar χ x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : extChar χ x = χ (Units.mk0 x hx) := by
      simpa using extChar_units χ (Units.mk0 x hx)
    have h2 : extChar χ x⁻¹ = χ (Units.mk0 x hx)⁻¹ := by
      have hxi : x⁻¹ = (((Units.mk0 x hx)⁻¹ : (ZMod p)ˣ) : ZMod p) := by simp
      rw [hxi, extChar_units]
    rw [h1, h2, star_char]

/-- Orthogonality of a nontrivial character: `∑ u : (ZMod p)ˣ, χ u = 0`. -/
lemma sum_char_eq_zero {χ : (ZMod p)ˣ →* ℂ} (hχ : χ ≠ 1) :
    ∑ u : (ZMod p)ˣ, χ u = 0 := by
  have hex : ∃ a : (ZMod p)ˣ, χ a ≠ 1 := by
    by_contra hall; push_neg at hall
    exact hχ (MonoidHom.ext hall)
  rcases hex with ⟨a, ha⟩
  have hshift : χ a * ∑ u : (ZMod p)ˣ, χ u = ∑ u : (ZMod p)ˣ, χ u := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun u => ?_)
    simp [map_mul]
  have hzero : (χ a - 1) * ∑ u : (ZMod p)ˣ, χ u = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

lemma sum_extChar_eq_zero {χ : (ZMod p)ˣ →* ℂ} (hχ : χ ≠ 1) :
    ∑ x : ZMod p, extChar χ x = 0 := by
  have hsplit : ∑ x : ZMod p, extChar χ x =
      extChar χ 0 + ∑ x ∈ Finset.univ.erase (0 : ZMod p), extChar χ x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  rw [hsplit, extChar_zero, zero_add]
  have hbij : ∑ x ∈ Finset.univ.erase (0 : ZMod p), extChar χ x = ∑ u : (ZMod p)ˣ, χ u := by
    refine Finset.sum_nbij (fun x => if hx : x = 0 then 1 else Units.mk0 x hx) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 hx1 x2 hx2 h
      have h1 : x1 ≠ 0 := (Finset.mem_erase.mp hx1).1
      have h2 : x2 ≠ 0 := (Finset.mem_erase.mp hx2).1
      simp only [dif_neg h1, dif_neg h2] at h
      exact congrArg Units.val h
    · intro u _
      refine ⟨(u : ZMod p), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, ?_⟩
      simp only [dif_neg u.ne_zero]; exact Units.ext rfl
    · intro x hx
      have h1 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp only [dif_neg h1, extChar]
  rw [hbij, sum_char_eq_zero hχ]

/-- The Jacobi sum `J(ψ, χ) = ∑ a : ZMod p, extChar ψ a * extChar χ (1 - a)`. -/
noncomputable def jacobiSum (ψ χ : (ZMod p)ˣ →* ℂ) : ℂ :=
  ∑ a : ZMod p, extChar ψ a * extChar χ (1 - a)

/-- **DIRECT 5-LINE BIJECTION PROOF OF `‖J(ψ, χ)‖² = p`**:
For any nontrivial characters `ψ, χ : (ZMod p)ˣ →* ℂ` with `ψ * χ ≠ 1`,
`‖jacobiSum ψ χ‖ ^ 2 = p` (and hence `‖jacobiSum ψ χ‖ = √p`). -/
theorem jacobiSum_norm_sq {ψ χ : (ZMod p)ˣ →* ℂ}
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) (hψχ : ψ * χ ≠ 1) :
    ‖jacobiSum ψ χ‖ ^ 2 = (p : ℝ) := by
  classical
  -- Restrict to `S = ZMod p \ {0, 1}` (cardinality `p - 2`)!
  let S : Finset (ZMod p) := (Finset.univ.erase 0).erase 1
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hScard : S.card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hJ_eq : jacobiSum ψ χ = ∑ a ∈ S, extChar ψ a * extChar χ (1 - a) := by
    dsimp only [jacobiSum]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => ?_)
    have : a = 0 ∨ a = 1 := by
      by_contra h; push_neg at h
      exact ha (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
    rcases this with rfl | rfl <;> simp
  -- Compute `J * star J` as a double sum over `S × S`!
  have hmul : jacobiSum ψ χ * starRingEnd ℂ (jacobiSum ψ χ) =
      ∑ ab ∈ S ×ˢ S, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹) := by
    rw [hJ_eq, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    simp only [map_mul, star_extChar, extChar_mul]
    ring
  -- Split `S ×ˢ S` into diagonal `ab.1 = ab.2` and off-diagonal `ab.1 ≠ ab.2`!
  let diag : Finset (ZMod p × ZMod p) := (S ×ˢ S).filter (fun ab => ab.1 = ab.2)
  let off : Finset (ZMod p × ZMod p) := (S ×ˢ S).filter (fun ab => ab.1 ≠ ab.2)
  have hsplit : ∑ ab ∈ S ×ˢ S, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹) =
      (∑ ab ∈ diag, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹)) +
      (∑ ab ∈ off, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun ab => ab.1 = ab.2)]
  -- Diagonal sum = `S.card = p - 2`!
  have hdiag : ∑ ab ∈ diag, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹) =
      (S.card : ℂ) := by
    have h1 : ∑ ab ∈ diag, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹) =
        ∑ _ab ∈ diag, (1 : ℂ) := by
      refine Finset.sum_congr rfl (fun ab hab => ?_)
      have hmem := (Finset.mem_filter.mp hab).1
      have heq := (Finset.mem_filter.mp hab).2
      have haS := (Finset.mem_product.mp hmem).1
      have ha0 : ab.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp haS).2).1
      have ha1 : ab.1 ≠ 1 := (Finset.mem_erase.mp haS).1
      have h1a : 1 - ab.1 ≠ 0 := sub_ne_zero.mpr ha1.symm
      rw [← heq, mul_inv_cancel₀ ha0, mul_inv_cancel₀ h1a, extChar_one, extChar_one, mul_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hbij : diag.card = S.card := by
      refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
      · intro ab hab; exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
      · intro ab1 hab1 ab2 hab2 h
        have e1 := (Finset.mem_filter.mp hab1).2
        have e2 := (Finset.mem_filter.mp hab2).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro a ha
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
    exact hbij
  -- Off-diagonal bijection `(a, b) ↦ (a * b⁻¹, (1 - a) * (1 - b)⁻¹)` from `off` onto `off`!
  have hoff : ∑ ab ∈ off, extChar ψ (ab.1 * ab.2⁻¹) * extChar χ ((1 - ab.1) * (1 - ab.2)⁻¹) =
      ∑ uv ∈ off, extChar ψ uv.1 * extChar χ uv.2 := by
    refine Finset.sum_nbij (fun ab => (ab.1 * ab.2⁻¹, (1 - ab.1) * (1 - ab.2)⁻¹)) ?_ ?_ ?_ ?_
    · -- Maps `off` into `off`!
      intro ab hab
      have hmem := (Finset.mem_filter.mp hab).1
      have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
      have haS := (Finset.mem_product.mp hmem).1
      have hbS := (Finset.mem_product.mp hmem).2
      have ha0 : ab.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp haS).2).1
      have ha1 : ab.1 ≠ 1 := (Finset.mem_erase.mp haS).1
      have hb0 : ab.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hbS).2).1
      have hb1 : ab.2 ≠ 1 := (Finset.mem_erase.mp hbS).1
      have h1a : 1 - ab.1 ≠ 0 := sub_ne_zero.mpr ha1.symm
      have h1b : 1 - ab.2 ≠ 0 := sub_ne_zero.mpr hb1.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨mul_ne_zero ha0 (inv_ne_zero hb0),
          Finset.mem_univ _⟩⟩
        intro h1; exact hne ((mul_inv_eq_one₀ hb0).mp h1)
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨mul_ne_zero h1a (inv_ne_zero h1b),
          Finset.mem_univ _⟩⟩
        intro h1
        have := (mul_inv_eq_one₀ h1b).mp h1
        exact hne (by linear_combination -this)
      · intro heq
        have hcross : ab.1 * (1 - ab.2) = (1 - ab.1) * ab.2 := by
          have := congrArg (fun z => z * ab.2 * (1 - ab.2)) heq
          field_simp [hb0, h1b] at this
          linear_combination this
        exact hne (by linear_combination hcross)
    · -- Injective on `off`!
      intro ab1 hab1 ab2 hab2 h
      simp only [Prod.mk.injEq] at h
      have recover : ∀ ab ∈ off,
          ab.2 = ((1 - ab.1) * (1 - ab.2)⁻¹ - 1) *
            ((1 - ab.1) * (1 - ab.2)⁻¹ - ab.1 * ab.2⁻¹)⁻¹ ∧
          ab.1 = (ab.1 * ab.2⁻¹) * ab.2 := by
        intro ab hab
        have hmem := (Finset.mem_filter.mp hab).1
        have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
        have hb0 : ab.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_product.mp hmem).2).2).1
        have hb1 : ab.2 ≠ 1 := (Finset.mem_erase.mp (Finset.mem_product.mp hmem).2).1
        have h1b : 1 - ab.2 ≠ 0 := sub_ne_zero.mpr hb1.symm
        have hden : (1 - ab.1) * (1 - ab.2)⁻¹ - ab.1 * ab.2⁻¹ ≠ 0 := by
          intro h0
          have h1 : (1 - ab.1) * (1 - ab.2)⁻¹ = ab.1 * ab.2⁻¹ := sub_eq_zero.mp h0
          have h2 : ab.2 * (1 - ab.1) = ab.1 * (1 - ab.2) := by
            field_simp [hb0, h1b] at h1; linear_combination h1
          exact hne (by linear_combination -h2)
        refine ⟨?_, by rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]⟩
        rw [eq_mul_inv_iff_mul_eq₀ hden]
        field_simp [hb0, h1b]
        ring
      have r1 := recover ab1 hab1
      have r2 := recover ab2 hab2
      have hb_eq : ab1.2 = ab2.2 := by rw [r1.1, r2.1, h.1, h.2]
      have ha_eq : ab1.1 = ab2.1 := by rw [r1.2, r2.2, h.1, hb_eq]
      exact Prod.ext ha_eq hb_eq
    · -- Surjective onto `off`!
      intro uv huv
      have hmem := (Finset.mem_filter.mp huv).1
      have hne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
      have huS := (Finset.mem_product.mp hmem).1
      have hvS := (Finset.mem_product.mp hmem).2
      have hu0 : uv.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).1
      have hu1 : uv.1 ≠ 1 := (Finset.mem_erase.mp huS).1
      have hv0 : uv.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hvS).2).1
      have hv1 : uv.2 ≠ 1 := (Finset.mem_erase.mp hvS).1
      have hvu : uv.2 - uv.1 ≠ 0 := sub_ne_zero.mpr hne.symm
      let b : ZMod p := (uv.2 - 1) * (uv.2 - uv.1)⁻¹
      let a : ZMod p := uv.1 * b
      have hb0 : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hv1) (inv_ne_zero hvu)
      have hb1 : b ≠ 1 := by
        intro h1
        have : uv.2 - 1 = uv.2 - uv.1 := (mul_inv_eq_one₀ hvu).mp h1
        exact hu1 (by linear_combination this)
      have ha0 : a ≠ 0 := mul_ne_zero hu0 hb0
      have ha1 : a ≠ 1 := by
        intro h1
        have h2 : uv.1 * (uv.2 - 1) = uv.2 - uv.1 := by
          have : a * (uv.2 - uv.1) = 1 * (uv.2 - uv.1) := by rw [h1]
          dsimp only [a, b] at this
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hvu, mul_one, one_mul] at this
          exact this
        have h3 : uv.2 * (uv.1 - 1) = 0 := by linear_combination h2
        exact (mul_eq_zero.mp h3).elim hv0 (sub_ne_zero.mpr hu1)
      have hab_ne : a ≠ b := by
        intro h; exact hu1 (mul_right_cancel₀ hb0 (by simpa [a] using h))
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩,
         Finset.mem_erase.mpr ⟨hb1, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩⟩, hab_ne⟩, ?_⟩
      ext
      · dsimp only [a]; rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      · have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
        have h1u : 1 - uv.1 ≠ 0 := sub_ne_zero.mpr hu1.symm
        dsimp only [a, b]
        field_simp [hvu, h1b, h1u]
        ring
    · intro _ _; rfl
  -- Evaluate `∑ uv ∈ off, ψ(u) χ(v) = (∑_{u ∈ S} ψ(u))(∑_{v ∈ S} χ(v)) - ∑_{u ∈ S} (ψχ)(u)`!
  have hsum_S : ∀ τ : (ZMod p)ˣ →* ℂ, τ ≠ 1 → ∑ u ∈ S, extChar τ u = -1 := by
    intro τ hτ
    have h0 := sum_extChar_eq_zero hτ
    have h1 : ∑ x : ZMod p, extChar τ x = extChar τ 0 + extChar τ 1 + ∑ u ∈ S, extChar τ u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ (1 : ZMod p)⟩)]
      ring
    rw [h0, extChar_zero, extChar_one, zero_add] at h1
    linear_combination -h1
  have hoff_eval : ∑ uv ∈ off, extChar ψ uv.1 * extChar χ uv.2 = 2 := by
    have htot : ∑ uv ∈ S ×ˢ S, extChar ψ uv.1 * extChar χ uv.2 =
        (∑ uv ∈ diag, extChar ψ uv.1 * extChar χ uv.2) +
        (∑ uv ∈ off, extChar ψ uv.1 * extChar χ uv.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun ab => ab.1 = ab.2)]
    have hprod : ∑ uv ∈ S ×ˢ S, extChar ψ uv.1 * extChar χ uv.2 =
        (∑ u ∈ S, extChar ψ u) * (∑ v ∈ S, extChar χ v) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hdiag2 : ∑ uv ∈ diag, extChar ψ uv.1 * extChar χ uv.2 = ∑ u ∈ S, extChar (ψ * χ) u := by
      refine Finset.sum_nbij (fun uv => uv.1) ?_ ?_ ?_ ?_
      · intro uv huv; exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
      · intro ab1 hab1 ab2 hab2 h
        exact Prod.ext h ((Finset.mem_filter.mp hab1).2.symm.trans
          (h.trans (Finset.mem_filter.mp hab2).2))
      · intro u hu
        exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
      · intro uv huv
        have heq := (Finset.mem_filter.mp huv).2
        rw [← heq]
        by_cases hu0 : uv.1 = 0
        · rw [hu0]; simp
        · simp [extChar, dif_neg hu0]
    rw [hprod, hdiag2, hsum_S ψ hψ, hsum_S χ hχ, hsum_S (ψ * χ) hψχ] at htot
    linear_combination -htot
  -- Assemble `J * star J = (p - 2) + 2 = p`!
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hnorm_c : jacobiSum ψ χ * starRingEnd ℂ (jacobiSum ψ χ) = (p : ℂ) := by
    rw [hmul, hsplit, hdiag, hoff, hoff_eval, hScard]
    have : ((p - 2 : ℕ) : ℂ) + 2 = (p : ℂ) := by
      rw [Nat.cast_sub hp2]; push_cast; ring
    exact this
  have hre := congrArg Complex.re hnorm_c
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.natCast_re] at hre
  exact hre

lemma jacobiSum_norm {ψ χ : (ZMod p)ˣ →* ℂ}
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) (hψχ : ψ * χ ≠ 1) :
    ‖jacobiSum ψ χ‖ = Real.sqrt p := by
  have hsq := jacobiSum_norm_sq hψ hχ hψχ
  have h0 : 0 ≤ ‖jacobiSum ψ χ‖ := norm_nonneg _
  rw [← Real.sqrt_sq h0, hsq]

/-- Shifted Jacobi sum identity: for `δ ≠ 0`,
`∑ u : ZMod p, extChar ψ u * extChar χ (u - δ) = extChar ψ δ * extChar χ (-δ) * jacobiSum ψ χ`. -/
lemma sum_shift_eq_jacobiSum (ψ χ : (ZMod p)ˣ →* ℂ) {δ : ZMod p} (hδ : δ ≠ 0) :
    ∑ u : ZMod p, extChar ψ u * extChar χ (u - δ) =
      extChar ψ δ * extChar χ (-δ) * jacobiSum ψ χ := by
  -- Substitute `u = δ * a`, so `u - δ = (-δ) * (1 - a)`!
  dsimp only [jacobiSum]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ δ hδ).symm _ _ (fun u => ?_)
  have hu : δ * ((Equiv.mulLeft₀ δ hδ).symm u) = u := (Equiv.mulLeft₀ δ hδ).apply_symm_apply u
  have hsub : u - δ = (-δ) * (1 - (Equiv.mulLeft₀ δ hδ).symm u) := by
    calc u - δ = δ * ((Equiv.mulLeft₀ δ hδ).symm u) - δ := by rw [hu]
      _ = (-δ) * (1 - (Equiv.mulLeft₀ δ hδ).symm u) := by ring
  rw [hsub]
  nth_rw 1 [← hu]
  rw [extChar_mul, extChar_mul]
  ring

/-- **ELEMENTARY JACOBI-SUM COSET-HITTING THEOREM**:
Let `p` be a prime, `d ≥ 1` an odd divisor of `(p - 1) / 4` (so `4 * d ∣ p - 1`),
`H ≤ (ZMod p)ˣ` the unique subgroup of index `d` (elements `u` with `u ^ ((p - 1) / d) = 1`),
and `δ ∈ H \ H²` a non-square.
If `(p - 1 : ℝ) > 2 * (d - 1) + 2 * (d - 1) ^ 2 * Real.sqrt p`,
then for EVERY `c : (ZMod p)ˣ`, there exists `m ∈ H` such that
`(m : ZMod p)^2 - δ` lies in the coset `c · H`! -/
theorem jacobi_sum_coset_hitting
    {d : ℕ} (hd_pos : 0 < d) (hd_odd : Odd d) (h4d : 4 * d ∣ p - 1)
    (H : Subgroup (ZMod p)ˣ)
    (hH_idx : H.index = d)
    (δ : ZMod p) (hδH : memNormNonSq H δ)
    (hthresh : (2 * (d - 1 : ℕ) + 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) < (p - 1 : ℝ))
    (c : (ZMod p)ˣ) :
    ∃ m : (ZMod p)ˣ, m ∈ H ∧
      ∃ h : (ZMod p)ˣ, h ∈ H ∧ (m : ZMod p) ^ 2 - δ = (c : ZMod p) * (h : ZMod p) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hδ0 : δ ≠ 0 := memNormSubgroup_ne_zero hδH.1
  -- Pick a primitive root `g` of `(ZMod p)ˣ` and construct the `d` characters trivial on `H`
  -- and the `2d` characters trivial on `H²` explicitly using `Complex.exp (2πi k / n)`!
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  -- Discrete log `dlog : (ZMod p)ˣ → ℕ` with `g ^ (dlog u) = u` and `dlog u < p - 1`.
  have hg1 : g ^ (p - 1) = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one g
  have hpow_mod : ∀ n : ℕ, g ^ (n % (p - 1)) = g ^ n := by
    intro n
    have hdm : (p - 1) * (n / (p - 1)) + n % (p - 1) = n := Nat.div_add_mod n (p - 1)
    conv_rhs => rw [← hdm, pow_add, pow_mul, hg1, one_pow, one_mul]
  have h1lt_pm1 : 1 < p - 1 := by
    have hpm1_pos : 0 < p - 1 := by omega
    rcases h4d with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by nlinarith
    nlinarith
  have hdlog_ex : ∀ u : (ZMod p)ˣ, ∃ k < p - 1, g ^ k = u := by
    intro u
    rcases hg u with ⟨k, hk⟩
    change g ^ k = u at hk
    have hpm1_pos : 0 < p - 1 := by omega
    cases k with
    | ofNat n =>
        refine ⟨n % (p - 1), Nat.mod_lt n hpm1_pos, ?_⟩
        rw [hpow_mod]; simpa using hk
    | negSucc n =>
        let m := (n + 1) * (p - 2)
        refine ⟨m % (p - 1), Nat.mod_lt m hpm1_pos, ?_⟩
        rw [hpow_mod]
        have hinv : g ^ (n + 1) * g ^ m = 1 := by
          rw [← pow_add]
          have heq : n + 1 + m = (p - 1) * (n + 1) := by
            dsimp only [m]
            have hp1 : p - 1 = (p - 2) + 1 := by omega
            rw [hp1]; ring
          rw [heq, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
        rw [← hk, zpow_negSucc]
        exact (inv_eq_of_mul_eq_one_right hinv).symm
  -- For any `m ∣ p - 1` and `j : ZMod m` (or `j : Fin m`), define the character
  -- `mkChar m hm j : (ZMod p)ˣ →* ℂ` sending `g ^ k ↦ exp(2πi * j * k / m)`!
  let mkChar (m : ℕ) (hm : m ∣ p - 1) (j : Fin m) : (ZMod p)ˣ →* ℂ :=
    { toFun := fun u =>
        let k := (hdlog_ex u).choose
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 * k : ℕ) : ℂ) / (m : ℂ))
      map_one' := by
        have hk : (hdlog_ex 1).choose = 0 := by
          have h1 := (hdlog_ex 1).choose_spec.2
          have hlt := (hdlog_ex 1).choose_spec.1
          have hd := orderOf_dvd_of_pow_eq_one h1
          rw [hord_g] at hd
          exact Nat.eq_zero_of_dvd_of_lt hd hlt
        simp [hk]
      map_mul' := by
        intro u v
        set ku := (hdlog_ex u).choose
        set kv := (hdlog_ex v).choose
        set kuv := (hdlog_ex (u * v)).choose
        have hu : g ^ ku = u := (hdlog_ex u).choose_spec.2
        have hv : g ^ kv = v := (hdlog_ex v).choose_spec.2
        have huv : g ^ kuv = u * v := (hdlog_ex (u * v)).choose_spec.2
        have hcong : ((p - 1 : ℕ) : ℤ) ∣ ((kuv : ℤ) - ((ku + kv : ℕ) : ℤ)) := by
          have heq : g ^ kuv = g ^ (ku + kv) := by rw [pow_add, hu, hv, huv]
          simpa [hord_g] using orderOf_dvd_sub_of_pow_eq heq
        have hm_z : (m : ℤ) ∣ ((kuv : ℤ) - ((ku + kv : ℕ) : ℤ)) :=
          dvd_trans (Int.ofNat_dvd.mpr hm) hcong
        rcases hm_z with ⟨q, hq⟩
        have hm0 : (m : ℂ) ≠ 0 := by
          have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
          exact Nat.cast_ne_zero.mpr hmpos.ne'
        dsimp only
        rw [← Complex.exp_add]
        -- Exponent difference is `2πi * j * q` (an integer multiple of `2πi`)!
        have hexp :
            2 * Real.pi * Complex.I * ((j.1 * kuv : ℕ) : ℂ) / (m : ℂ) =
            (2 * Real.pi * Complex.I * ((j.1 * ku : ℕ) : ℂ) / (m : ℂ) +
             2 * Real.pi * Complex.I * ((j.1 * kv : ℕ) : ℂ) / (m : ℂ)) +
            ((j.1 : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
          have hq_c : (kuv : ℂ) = (ku : ℂ) + (kv : ℂ) + (m : ℂ) * (q : ℂ) := by
            have := congrArg (Int.cast (R := ℂ)) hq
            push_cast at this; linear_combination this
          push_cast
          rw [hq_c]
          field_simp [hm0]
          try ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] }
  -- Crucial: characterize `u ∈ H` and `u ∈ H²` in terms of `dlog u`!
  -- Since `(ZMod p)ˣ` is cyclic of order `p - 1` and `H.index = d ∣ p - 1`,
  -- `u ∈ H ↔ d ∣ (hdlog_ex u).choose`!
  have hmemH_iff : ∀ u : (ZMod p)ˣ, u ∈ H ↔ d ∣ (hdlog_ex u).choose := by
    have hd_dvd : d ∣ p - 1 := dvd_trans (by exact ⟨4, by ring⟩) h4d
    have hHcard : Fintype.card H = (p - 1) / d := by
      have hlag := Subgroup.card_mul_index H
      rw [hH_idx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_u] at hlag
      exact Nat.eq_div_of_mul_eq_left hd_pos.ne' hlag
    -- Every `h ∈ H` satisfies `h ^ ((p-1)/d) = 1`, hence `d ∣ dlog h`!
    have hH_sub : ∀ u : (ZMod p)ˣ, u ∈ H → d ∣ (hdlog_ex u).choose := by
      intro u hu
      have hpow1 : u ^ ((p - 1) / d) = 1 := by
        have := pow_card_eq_one (x := (⟨u, hu⟩ : H))
        rw [hHcard] at this
        exact congrArg Subtype.val this
      rw [← (hdlog_ex u).choose_spec.2, ← pow_mul] at hpow1
      have hdvd := orderOf_dvd_of_pow_eq_one hpow1
      rw [hord_g] at hdvd
      have hpm1 : p - 1 = d * ((p - 1) / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hdvd2 : d * ((p - 1) / d) ∣ (hdlog_ex u).choose * ((p - 1) / d) := by rwa [← hpm1]
      have hqpos : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      exact (Nat.mul_dvd_mul_iff_right hqpos).mp hdvd2
    -- Conversely, the set `{u | d ∣ dlog u}` has cardinality `(p - 1) / d = |H|`, so it equals `H`!
    have hS_card : (Finset.univ.filter (fun u : (ZMod p)ˣ => d ∣ (hdlog_ex u).choose)).card =
        (p - 1) / d := by
      rw [← Finset.card_range ((p - 1) / d)]
      refine Finset.card_bij (fun u _ => (hdlog_ex u).choose / d) ?_ ?_ ?_
      · intro u hu
        have hlt := (hdlog_ex u).choose_spec.1
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by
          rwa [mul_comm, Nat.mul_div_cancel' hd_dvd]))
      · intro u1 hu1 u2 hu2 heq
        have hd1 := (Finset.mem_filter.mp hu1).2
        have hd2 := (Finset.mem_filter.mp hu2).2
        have hk : (hdlog_ex u1).choose = (hdlog_ex u2).choose := by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        rw [← (hdlog_ex u1).choose_spec.2, ← (hdlog_ex u2).choose_spec.2, hk]
      · intro q hq
        have hqlt := Finset.mem_range.mp hq
        have hlt : d * q < p - 1 := by
          calc d * q < d * ((p - 1) / d) := Nat.mul_lt_mul_of_pos_left hqlt hd_pos
            _ = p - 1 := Nat.mul_div_cancel' hd_dvd
        let u := g ^ (d * q)
        have hdu : (hdlog_ex u).choose = d * q :=
          pow_inj_of_lt_orderOf (by rw [hord_g]; exact (hdlog_ex u).choose_spec.1)
            (by rw [hord_g]; exact hlt) (hdlog_ex u).choose_spec.2
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, hdu⟩⟩, ?_⟩
        rw [hdu, Nat.mul_div_cancel_left q hd_pos]
    intro u
    constructor
    · exact hH_sub u
    · intro hdu
      have hsub : Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H) ⊆
          Finset.univ.filter (fun x : (ZMod p)ˣ => d ∣ (hdlog_ex x).choose) := by
        intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_sub x (Finset.mem_filter.mp hx).2⟩
      have hceq : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H)).card =
          (Finset.univ.filter (fun x : (ZMod p)ˣ => d ∣ (hdlog_ex x).choose)).card := by
        rw [hS_card, ← hHcard]
        exact (Fintype.card_subtype _).symm
      have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hceq.symm)
      have : u ∈ Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H) := by
        rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu⟩
      exact (Finset.mem_filter.mp this).2
  -- Helper: `dlog` of a square in `H`! Since `2 * d ∣ p - 1`, `2 * d ∣ dlog u ↔ ∃ m ∈ H, m ^ 2 = u`!
  have h2d_dvd : 2 * d ∣ p - 1 := dvd_trans ⟨2, by ring⟩ h4d
  have hd_dvd : d ∣ p - 1 := dvd_trans ⟨4, by ring⟩ h4d
  have hmemH2_iff : ∀ u : (ZMod p)ˣ,
      (2 * d ∣ (hdlog_ex u).choose) ↔ ∃ m : (ZMod p)ˣ, m ∈ H ∧ m ^ 2 = u := by
    intro u
    constructor
    · rintro ⟨q, hq⟩
      let m := g ^ (d * q)
      have hm_dlog : d ∣ (hdlog_ex m).choose := by
        have hdz : (d : ℤ) ∣ ((hdlog_ex m).choose : ℤ) := by
          have h1 : (d : ℤ) ∣ (((hdlog_ex m).choose : ℤ) - ((d * q : ℕ) : ℤ)) :=
            dvd_trans (Int.ofNat_dvd.mpr hd_dvd)
              (by simpa [hord_g] using orderOf_dvd_sub_of_pow_eq (hdlog_ex m).choose_spec.2)
          have h2 : (d : ℤ) ∣ ((d * q : ℕ) : ℤ) := ⟨q, by push_cast; ring⟩
          simpa using dvd_add h1 h2
        exact Int.ofNat_dvd.mp hdz
      refine ⟨m, (hmemH_iff m).mpr hm_dlog, ?_⟩
      dsimp only [m]
      rw [← pow_mul, show d * q * 2 = 2 * d * q by ring, ← hq, (hdlog_ex u).choose_spec.2]
    · rintro ⟨m, hmH, rfl⟩
      have hdm : d ∣ (hdlog_ex m).choose := (hmemH_iff m).mp hmH
      rcases hdm with ⟨q, hq⟩
      have hpow_eq : g ^ (hdlog_ex (m ^ 2)).choose = g ^ (2 * d * q) := by
        rw [(hdlog_ex (m ^ 2)).choose_spec.2, show 2 * d * q = (d * q) * 2 by ring, pow_mul,
          ← hq, (hdlog_ex m).choose_spec.2]
      have h2dz : (2 * d : ℤ) ∣ ((hdlog_ex (m ^ 2)).choose : ℤ) := by
        have h1 : ((2 * d : ℕ) : ℤ) ∣ (((hdlog_ex (m ^ 2)).choose : ℤ) - ((2 * d * q : ℕ) : ℤ)) :=
          dvd_trans (Int.ofNat_dvd.mpr h2d_dvd)
            (by simpa [hord_g] using orderOf_dvd_sub_of_pow_eq hpow_eq)
        have h2 : ((2 * d : ℕ) : ℤ) ∣ ((2 * d * q : ℕ) : ℤ) := ⟨q, by push_cast; ring⟩
        simpa using dvd_add h1 h2
      exact Int.ofNat_dvd.mp (by simpa using h2dz)
  -- Indicator sum over `Fin m`: `∑ j : Fin m, mkChar m hm j u = if m ∣ dlog u then m else 0`!
  have hind_char : ∀ (m : ℕ) (hm : m ∣ p - 1) (u : (ZMod p)ˣ),
      ∑ j : Fin m, mkChar m hm j u = if m ∣ (hdlog_ex u).choose then (m : ℂ) else 0 := by
    intro m hm u
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
    let k := (hdlog_ex u).choose
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
    have hterm : ∀ j : Fin m, mkChar m hm j u = ζ ^ j.1 := by
      intro j
      show Complex.exp _ = _
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    by_cases hdiv : m ∣ k
    · rw [if_pos hdiv]
      rcases hdiv with ⟨q, hq⟩
      have hζ1 : ζ = 1 := by
        dsimp only [ζ]
        have : 2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) = (q : ℕ) * (2 * Real.pi * Complex.I) := by
          rw [hq]; push_cast; field_simp [hm0]
        rw [this, Complex.exp_nat_mul_two_pi_mul_I]
      simp [hζ1]
    · rw [if_neg hdiv]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk_eq : (k : ℂ) = (n : ℂ) * (m : ℂ) := by
          have := mul_left_cancel₀ hpi (by
            calc (2 * Real.pi * Complex.I) * ((k : ℂ) / (m : ℂ))
                = 2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) := by ring
              _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
              _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring)
          exact (div_eq_iff hm0).mp this
        have hk_eq' : ((k : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by push_cast; exact hk_eq
        have hk_z : (k : ℤ) = n * (m : ℤ) := Int.cast_injective hk_eq'
        have hdivz : (m : ℤ) ∣ (k : ℤ) := ⟨n, by linarith⟩
        exact hdiv (Int.ofNat_dvd.mp hdivz)
      have hζm : ζ ^ m = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have : (m : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
            (k : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hm0]
        rw [this, Complex.exp_nat_mul_two_pi_mul_I]
      have hgeom := geom_sum_mul ζ m
      rw [hζm, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  -- Character nontriviality: `mkChar m hm j = 1 ↔ j.1 = 0`!
  have hchar_eq_one_iff : ∀ (m : ℕ) (hm : m ∣ p - 1) (j : Fin m),
      mkChar m hm j = 1 ↔ j.1 = 0 := by
    intro m hm j
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
    constructor
    · intro h1
      have hg1 : mkChar m hm j g = 1 := by rw [h1]; rfl
      -- Note `dlog g = 1` (since `p - 1 ≥ 4 > 1`)!
      have hdlog_g : (hdlog_ex g).choose = 1 :=
        pow_inj_of_lt_orderOf (by rw [hord_g]; exact (hdlog_ex g).choose_spec.1)
          (by rw [hord_g]; exact h1lt_pm1)
          (by simpa using (hdlog_ex g).choose_spec.2)
      change Complex.exp _ = 1 at hg1
      rw [hdlog_g, mul_one, Complex.exp_eq_one_iff] at hg1
      rcases hg1 with ⟨n, hn⟩
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hj_eq : (j.1 : ℂ) = (n : ℂ) * (m : ℂ) := by
        have := mul_left_cancel₀ hpi (by
          calc (2 * Real.pi * Complex.I) * ((j.1 : ℂ) / (m : ℂ))
              = 2 * Real.pi * Complex.I * (j.1 : ℂ) / (m : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring)
        exact (div_eq_iff hm0).mp this
      have hj_eq' : ((j.1 : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) := by push_cast; exact hj_eq
      have hj_z : (j.1 : ℤ) = n * (m : ℤ) := Int.cast_injective hj_eq'
      have hdvd : m ∣ j.1 := Int.ofNat_dvd.mp ⟨n, by linarith⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd j.2
    · intro hj0
      ext u; simp [mkChar, hj0]
  -- Define the exact count `N_fin` of `u ∈ ZMod p` with `u ∈ H²` AND `u - δ ∈ c · H`!
  let N_fin : Finset (ZMod p) := Finset.univ.filter (fun u =>
    ∃ (hu : u ≠ 0) (hud : u - δ ≠ 0),
      2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose ∧
      d ∣ (hdlog_ex (c⁻¹ * Units.mk0 (u - δ) hud)).choose)
  -- Helper: character orthogonality on `u - δ` shifted by `c⁻¹`!
  have hind_u_sub : ∀ u : ZMod p,
      ∑ j2 : Fin d, mkChar d hd_dvd j2 c⁻¹ * extChar (mkChar d hd_dvd j2) (u - δ) =
        if hud : u - δ ≠ 0 then
          if d ∣ (hdlog_ex (c⁻¹ * Units.mk0 (u - δ) hud)).choose then (d : ℂ) else 0
        else 0 := by
    intro u
    by_cases hud : u - δ = 0
    · simp [hud]
    · rw [dif_pos hud]
      have hterm : ∀ j2 : Fin d,
          mkChar d hd_dvd j2 c⁻¹ * extChar (mkChar d hd_dvd j2) (u - δ) =
            mkChar d hd_dvd j2 (c⁻¹ * Units.mk0 (u - δ) hud) := by
        intro j2
        rw [extChar, dif_neg hud, ← map_mul]
      simp_rw [hterm]
      exact hind_char d hd_dvd (c⁻¹ * Units.mk0 (u - δ) hud)
  have hind_u : ∀ u : ZMod p,
      ∑ j1 : Fin (2 * d), extChar (mkChar (2 * d) h2d_dvd j1) u =
        if hu : u ≠ 0 then
          if 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose then ((2 * d : ℕ) : ℂ) else 0
        else 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · rw [dif_pos hu]
      have hterm : ∀ j1 : Fin (2 * d),
          extChar (mkChar (2 * d) h2d_dvd j1) u = mkChar (2 * d) h2d_dvd j1 (Units.mk0 u hu) := by
        intro j1; rw [extChar, dif_neg hu]
      simp_rw [hterm]
      exact hind_char (2 * d) h2d_dvd (Units.mk0 u hu)
  -- Exact identity: `(2 * d * d) * N_fin.card = ∑ j2, ∑ j1, χ_{j2}(c⁻¹) * ∑ u, ψ_{j1}(u) χ_{j2}(u - δ)`!
  have hcount_eq : ((2 * d * d : ℕ) : ℂ) * (N_fin.card : ℂ) =
      ∑ j2 : Fin d, ∑ j1 : Fin (2 * d),
        mkChar d hd_dvd j2 c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
            extChar (mkChar d hd_dvd j2) (u - δ) := by
    have hrhs_swap' :
        ∑ j2 : Fin d, ∑ j1 : Fin (2 * d),
          mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
              extChar (mkChar d hd_dvd j2) (u - δ) =
        ∑ u : ZMod p,
          (∑ j1 : Fin (2 * d), extChar (mkChar (2 * d) h2d_dvd j1) u) *
          (∑ j2 : Fin d, mkChar d hd_dvd j2 c⁻¹ * extChar (mkChar d hd_dvd j2) (u - δ)) := by
      have h1 : ∀ j2 : Fin d,
          ∑ j1 : Fin (2 * d),
            mkChar d hd_dvd j2 c⁻¹ *
              ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
                extChar (mkChar d hd_dvd j2) (u - δ) =
          ∑ u : ZMod p,
            (∑ j1 : Fin (2 * d), extChar (mkChar (2 * d) h2d_dvd j1) u) *
            (mkChar d hd_dvd j2 c⁻¹ * extChar (mkChar d hd_dvd j2) (u - δ)) := by
        intro j2
        trans ∑ j1 : Fin (2 * d), ∑ u : ZMod p,
            extChar (mkChar (2 * d) h2d_dvd j1) u *
            (mkChar d hd_dvd j2 c⁻¹ * extChar (mkChar d hd_dvd j2) (u - δ))
        · refine Finset.sum_congr rfl (fun j1 _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => by ring)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => (Finset.sum_mul _ _ _).symm)
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
    rw [hrhs_swap']
    have hterm_u : ∀ u : ZMod p,
        (∑ j1 : Fin (2 * d), extChar (mkChar (2 * d) h2d_dvd j1) u) *
        (∑ j2 : Fin d, mkChar d hd_dvd j2 c⁻¹ * extChar (mkChar d hd_dvd j2) (u - δ)) =
          if u ∈ N_fin then ((2 * d * d : ℕ) : ℂ) else 0 := by
      intro u
      rw [hind_u u, hind_u_sub u]
      by_cases hu : u = 0
      · have hnot : u ∉ N_fin := by
          intro hmem; rcases (Finset.mem_filter.mp hmem).2 with ⟨hu', _⟩; exact hu' hu
        subst hu; simp [hnot]
      · by_cases hud : u - δ = 0
        · have hnot : u ∉ N_fin := by
            intro hmem; rcases (Finset.mem_filter.mp hmem).2 with ⟨_, hud', _⟩; exact hud' hud
          simp [hu, hud, hnot]
        · rw [dif_pos hu, dif_pos hud]
          by_cases h1 : 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose
          · by_cases h2 : d ∣ (hdlog_ex (c⁻¹ * Units.mk0 (u - δ) hud)).choose
            · have hmem : u ∈ N_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hud, h1, h2⟩
              rw [if_pos h1, if_pos h2, if_pos hmem]; push_cast; ring
            · have hnot : u ∉ N_fin := by
                intro hmem; rcases (Finset.mem_filter.mp hmem).2 with ⟨_, _, _, h2'⟩; exact h2 h2'
              rw [if_pos h1, if_neg h2, if_neg hnot, mul_zero]
          · have hnot : u ∉ N_fin := by
              intro hmem; rcases (Finset.mem_filter.mp hmem).2 with ⟨_, _, h1', _⟩; exact h1 h1'
            rw [if_neg h1, if_neg hnot, zero_mul]
    simp_rw [hterm_u]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split the outer sum over `j2 : Fin d` into `j2 = 0` (`χ = 1`) and `j2 ≠ 0` (`χ ≠ 1`)!
  let j2_zero : Fin d := ⟨0, hd_pos⟩
  have hsplit_j2 :
      ∑ j2 : Fin d, ∑ j1 : Fin (2 * d),
        mkChar d hd_dvd j2 c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
            extChar (mkChar d hd_dvd j2) (u - δ) =
      (∑ j1 : Fin (2 * d),
        mkChar d hd_dvd j2_zero c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
            extChar (mkChar d hd_dvd j2_zero) (u - δ)) +
      (∑ j2 ∈ Finset.univ.erase j2_zero, ∑ j1 : Fin (2 * d),
        mkChar d hd_dvd j2 c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
            extChar (mkChar d hd_dvd j2) (u - δ)) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j2_zero)).symm
  -- Evaluate the `j2 = 0` main term: it equals `(p - 1 : ℂ)` EXACTLY!
  have hmain :
      ∑ j1 : Fin (2 * d),
        mkChar d hd_dvd j2_zero c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
            extChar (mkChar d hd_dvd j2_zero) (u - δ) = ((p - 1 : ℕ) : ℂ) := by
    have hch0 : mkChar d hd_dvd j2_zero = 1 := (hchar_eq_one_iff d hd_dvd j2_zero).mpr rfl
    simp_rw [hch0, MonoidHom.one_apply, one_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ u : ZMod p,
        ∑ j1 : Fin (2 * d), extChar (mkChar (2 * d) h2d_dvd j1) u * extChar (1 : (ZMod p)ˣ →* ℂ) (u - δ) =
          if hu : u ≠ 0 then
            if 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose then ((2 * d : ℕ) : ℂ) else 0
          else 0 := by
      intro u
      rw [← Finset.sum_mul, hind_u u]
      by_cases hu : u = 0
      · simp [hu]
      · rw [dif_pos hu]
        by_cases h2du : 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose
        · rw [if_pos h2du]
          -- Since `u ∈ H²` is a SQUARE and `δ` is a NON-SQUARE, `u ≠ δ` (so `u - δ ≠ 0`)!
          have hud : u - δ ≠ 0 := by
            intro h0
            have huδ : u = δ := sub_eq_zero.mp h0
            rcases (hmemH2_iff (Units.mk0 u hu)).mp h2du with ⟨m, _, hm2⟩
            apply hδH.2
            refine ⟨(m : ZMod p), ?_⟩
            have := congrArg Units.val hm2
            simpa [huδ, sq] using this.symm
          rw [extChar, dif_neg hud, MonoidHom.one_apply, mul_one]
        · rw [if_neg h2du, zero_mul]
    simp_rw [hterm]
    -- Count how many `u ≠ 0` satisfy `2 * d ∣ dlog u`: exactly `(p - 1) / (2 * d)`!
    let U2d : Finset (ZMod p) := Finset.univ.filter (fun u =>
      ∃ hu : u ≠ 0, 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose)
    have hsum_U : ∑ u : ZMod p,
        (if hu : u ≠ 0 then
          if 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose then ((2 * d : ℕ) : ℂ) else 0
        else 0) = ((2 * d : ℕ) : ℂ) * (U2d.card : ℂ) := by
      have hite : ∀ u : ZMod p,
          (if hu : u ≠ 0 then
            if 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose then ((2 * d : ℕ) : ℂ) else 0
          else 0) = if u ∈ U2d then ((2 * d : ℕ) : ℂ) else 0 := by
        intro u
        by_cases hu : u = 0
        · have hnot : u ∉ U2d := by
            intro hmem; rcases (Finset.mem_filter.mp hmem).2 with ⟨hu', _⟩; exact hu' hu
          subst hu; simp [hnot]
        · rw [dif_pos hu]
          by_cases h1 : 2 * d ∣ (hdlog_ex (Units.mk0 u hu)).choose
          · have hmem : u ∈ U2d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h1⟩
            rw [if_pos h1, if_pos hmem]
          · have hnot : u ∉ U2d := by
              intro hmem; rcases (Finset.mem_filter.mp hmem).2 with ⟨_, h1'⟩; exact h1 h1'
            rw [if_neg h1, if_neg hnot]
      simp_rw [hite]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hU2d_card : U2d.card = (p - 1) / (2 * d) := by
      have h2dpos : 0 < 2 * d := by omega
      rw [← Finset.card_range ((p - 1) / (2 * d))]
      refine Finset.card_bij (fun (u : ZMod p) (hu : u ∈ U2d) =>
        (hdlog_ex (Units.mk0 u (Finset.mem_filter.mp hu).2.choose)).choose / (2 * d)) ?_ ?_ ?_
      · intro u hu
        have hlt := (hdlog_ex (Units.mk0 u (Finset.mem_filter.mp hu).2.choose)).choose_spec.1
        exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul h2dpos).mpr (by
          rw [Nat.div_mul_cancel h2d_dvd]; exact hlt))
      · intro u1 hu1 u2 hu2 heq
        have h1 := (Finset.mem_filter.mp hu1).2.choose_spec
        have h2 := (Finset.mem_filter.mp hu2).2.choose_spec
        have hk : (hdlog_ex (Units.mk0 u1 (Finset.mem_filter.mp hu1).2.choose)).choose =
            (hdlog_ex (Units.mk0 u2 (Finset.mem_filter.mp hu2).2.choose)).choose := by
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        have hu_eq : Units.mk0 u1 (Finset.mem_filter.mp hu1).2.choose =
            Units.mk0 u2 (Finset.mem_filter.mp hu2).2.choose := by
          rw [← (hdlog_ex (Units.mk0 u1 (Finset.mem_filter.mp hu1).2.choose)).choose_spec.2,
              ← (hdlog_ex (Units.mk0 u2 (Finset.mem_filter.mp hu2).2.choose)).choose_spec.2, hk]
        exact congrArg Units.val hu_eq
      · intro q hq
        have hqlt := Finset.mem_range.mp hq
        have hlt : 2 * d * q < p - 1 := by
          calc 2 * d * q < 2 * d * ((p - 1) / (2 * d)) := Nat.mul_lt_mul_of_pos_left hqlt h2dpos
            _ = p - 1 := Nat.mul_div_cancel' h2d_dvd
        let u_unit := g ^ (2 * d * q)
        have hdu : (hdlog_ex u_unit).choose = 2 * d * q :=
          pow_inj_of_lt_orderOf (by rw [hord_g]; exact (hdlog_ex u_unit).choose_spec.1)
            (by rw [hord_g]; exact hlt) (hdlog_ex u_unit).choose_spec.2
        have hu_mem : (u_unit : ZMod p) ∈ U2d := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u_unit.ne_zero, ?_⟩
          have heqU : Units.mk0 (u_unit : ZMod p) u_unit.ne_zero = u_unit := Units.ext rfl
          rw [heqU, hdu]; exact ⟨q, rfl⟩
        refine ⟨(u_unit : ZMod p), hu_mem, ?_⟩
        have heqU : Units.mk0 (u_unit : ZMod p) (Finset.mem_filter.mp hu_mem).2.choose = u_unit :=
          Units.ext rfl
        rw [heqU, hdu, Nat.mul_div_cancel_left q h2dpos]
    rw [hsum_U, hU2d_card]
    norm_cast
    exact Nat.mul_div_cancel' h2d_dvd
  -- Bound the error sum over `j2 ≠ 0`!
  have herr_bound :
      ‖∑ j2 ∈ Finset.univ.erase j2_zero, ∑ j1 : Fin (2 * d),
        mkChar d hd_dvd j2 c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
            extChar (mkChar d hd_dvd j2) (u - δ)‖ ≤
      (2 * (d - 1 : ℕ) + 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) := by
    -- Bound each `j2 ≠ 0` inner sum by `2 + 2 * (d - 1) * √p`!
    have hj2_bound : ∀ j2 ∈ Finset.univ.erase j2_zero,
        ‖∑ j1 : Fin (2 * d),
          mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
              extChar (mkChar d hd_dvd j2) (u - δ)‖ ≤
        2 + (2 * (d - 1 : ℕ) : ℝ) * Real.sqrt p := by
      intro j2 hj2
      have hj2_ne : j2 ≠ j2_zero := (Finset.mem_erase.mp hj2).1
      have hj2_pos : 0 < j2.1 := by
        by_contra h; exact hj2_ne (Fin.ext (by change j2.1 = 0; omega))
      have hχ_ne1 : mkChar d hd_dvd j2 ≠ 1 :=
        mt (hchar_eq_one_iff d hd_dvd j2).mp (by omega)
      -- Identify the TWO special indices in `Fin (2 * d)`:
      -- `j1_zero = 0` (`ψ = 1`) and `j1_inv = 2 * (d - j2.1)` (`ψ * χ = 1`)!
      let j1_zero : Fin (2 * d) := ⟨0, by omega⟩
      let j1_inv : Fin (2 * d) := ⟨2 * (d - j2.1), by have := j2.2; omega⟩
      have hj1_ne : j1_inv ≠ j1_zero := fun h => by
        have hval : 2 * (d - j2.1) = 0 := congrArg Fin.val h
        have := j2.2; omega
      -- Bound `j1_zero` term by `1`!
      have hb0 : ‖mkChar d hd_dvd j2 c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1_zero) u *
            extChar (mkChar d hd_dvd j2) (u - δ)‖ ≤ 1 := by
        rw [norm_mul, char_norm_one, one_mul]
        have hψ1 : mkChar (2 * d) h2d_dvd j1_zero = 1 :=
          (hchar_eq_one_iff (2 * d) h2d_dvd j1_zero).mpr rfl
        rw [hψ1]
        have hsum : ∑ u : ZMod p, extChar (1 : (ZMod p)ˣ →* ℂ) u *
            extChar (mkChar d hd_dvd j2) (u - δ) = -extChar (mkChar d hd_dvd j2) (-δ) := by
          have h0 : ∑ u : ZMod p, extChar (mkChar d hd_dvd j2) (u - δ) = 0 := by
            rw [← sum_extChar_eq_zero hχ_ne1]
            exact Fintype.sum_equiv (Equiv.subRight δ) _ _ (fun _ => rfl)
          have hsplit0 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
            (fun u => extChar (mkChar d hd_dvd j2) (u - δ)) (Finset.mem_univ 0)).symm
          have hsplit1 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
            (fun u => extChar (1 : (ZMod p)ˣ →* ℂ) u * extChar (mkChar d hd_dvd j2) (u - δ))
            (Finset.mem_univ 0)).symm
          have herase : ∑ u ∈ Finset.univ.erase (0 : ZMod p),
              extChar (1 : (ZMod p)ˣ →* ℂ) u * extChar (mkChar d hd_dvd j2) (u - δ) =
              ∑ u ∈ Finset.univ.erase (0 : ZMod p), extChar (mkChar d hd_dvd j2) (u - δ) := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
            simp [extChar, dif_neg hu0]
          rw [hsplit1, extChar_zero, zero_mul, zero_add, herase]
          rw [hsplit0, zero_sub] at h0
          linear_combination h0
        rw [hsum, norm_neg, extChar, dif_neg (neg_ne_zero.mpr hδ0), char_norm_one]
      -- Bound `j1_inv` term by `1`!
      have hbinv : ‖mkChar d hd_dvd j2 c⁻¹ *
          ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1_inv) u *
            extChar (mkChar d hd_dvd j2) (u - δ)‖ ≤ 1 := by
        rw [norm_mul, char_norm_one, one_mul]
        -- Check `mkChar (2d) _ j1_inv * mkChar d _ j2 = 1`!
        have hprod1 : mkChar (2 * d) h2d_dvd j1_inv * mkChar d hd_dvd j2 = 1 := by
          ext u
          show Complex.exp _ * Complex.exp _ = 1
          rw [← Complex.exp_add]
          set k := (hdlog_ex u).choose
          have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hexp :
              2 * Real.pi * Complex.I * (((2 * (d - j2.1)) * k : ℕ) : ℂ) / ((2 * d : ℕ) : ℂ) +
              2 * Real.pi * Complex.I * ((j2.1 * k : ℕ) : ℂ) / (d : ℂ) =
              (k : ℕ) * (2 * Real.pi * Complex.I) := by
            have hjle : j2.1 ≤ d := le_of_lt j2.2
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjle, Nat.cast_mul]
            push_cast
            field_simp [hd0]
            ring
          rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
        have hsum : ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1_inv) u *
            extChar (mkChar d hd_dvd j2) (u - δ) = -1 := by
          -- For `u ≠ 0`, `ψ(u) * χ(u - δ) = χ(u⁻¹ * (u - δ)) = χ(1 - δ * u⁻¹)`!
          have hterm : ∀ u : ZMod p,
              extChar (mkChar (2 * d) h2d_dvd j1_inv) u * extChar (mkChar d hd_dvd j2) (u - δ) =
                if u = 0 then 0 else extChar (mkChar d hd_dvd j2) (1 - δ * u⁻¹) := by
            intro u
            by_cases hu : u = 0
            · simp [hu]
            · rw [if_neg hu]
              have hψ_eq : extChar (mkChar (2 * d) h2d_dvd j1_inv) u =
                  extChar (mkChar d hd_dvd j2) u⁻¹ := by
                have h1 : mkChar (2 * d) h2d_dvd j1_inv (Units.mk0 u hu) *
                    mkChar d hd_dvd j2 (Units.mk0 u hu) = 1 := by
                  simpa using congrArg (fun f : (ZMod p)ˣ →* ℂ => f (Units.mk0 u hu)) hprod1
                have h2 : mkChar d hd_dvd j2 (Units.mk0 u hu)⁻¹ *
                    mkChar d hd_dvd j2 (Units.mk0 u hu) = 1 := by
                  rw [← map_mul, inv_mul_cancel, map_one]
                have hne : mkChar d hd_dvd j2 (Units.mk0 u hu) ≠ 0 := by
                  intro hz; rw [hz, mul_zero] at h2; exact zero_ne_one h2
                have hinv : mkChar (2 * d) h2d_dvd j1_inv (Units.mk0 u hu) =
                    mkChar d hd_dvd j2 (Units.mk0 u hu)⁻¹ :=
                  mul_right_cancel₀ hne (h1.trans h2.symm)
                have hiu : u⁻¹ = (((Units.mk0 u hu)⁻¹ : (ZMod p)ˣ) : ZMod p) := by simp
                rw [extChar, dif_neg hu, hinv, hiu, extChar_units]
              rw [hψ_eq, ← extChar_mul]
              congr 1
              rw [mul_sub, inv_mul_cancel₀ hu, mul_comm]
          simp_rw [hterm]
          have h0 := sum_extChar_eq_zero hχ_ne1
          -- Map `u ∈ ZMod p \ {0}` bijectively to `w = 1 - δ * u⁻¹ ∈ ZMod p \ {1}`!
          have hbij : ∑ u ∈ Finset.univ.erase (0 : ZMod p),
              extChar (mkChar d hd_dvd j2) (1 - δ * u⁻¹) =
              ∑ w ∈ Finset.univ.erase (1 : ZMod p), extChar (mkChar d hd_dvd j2) w := by
            refine Finset.sum_nbij (fun u => 1 - δ * u⁻¹) ?_ ?_ ?_ ?_
            · intro u hu
              have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro h1
              have : δ * u⁻¹ = 0 := by linear_combination -h1
              exact (mul_eq_zero.mp this).elim hδ0 (inv_ne_zero hu0)
            · intro u1 hu1 u2 hu2 h
              have h1 : δ * u1⁻¹ = δ * u2⁻¹ := by linear_combination -h
              exact inv_injective (mul_left_cancel₀ hδ0 h1)
            · intro w hw
              have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
              have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
              refine ⟨δ * (1 - w)⁻¹, Finset.mem_erase.mpr
                ⟨mul_ne_zero hδ0 (inv_ne_zero h1w), Finset.mem_univ _⟩, ?_⟩
              field_simp [hδ0, h1w]; ring
            · intro _ _; rfl
          have hsplit0 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
            (fun u => if u = 0 then (0 : ℂ) else extChar (mkChar d hd_dvd j2) (1 - δ * u⁻¹))
            (Finset.mem_univ 0)).symm
          rw [hsplit0, if_pos rfl, zero_add]
          have hcongr : ∑ u ∈ Finset.univ.erase (0 : ZMod p),
              (if u = 0 then (0 : ℂ) else extChar (mkChar d hd_dvd j2) (1 - δ * u⁻¹)) =
              ∑ u ∈ Finset.univ.erase (0 : ZMod p), extChar (mkChar d hd_dvd j2) (1 - δ * u⁻¹) := by
            refine Finset.sum_congr rfl (fun u hu => if_neg (Finset.mem_erase.mp hu).1)
          rw [hcongr, hbij]
          have hsplit1 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
            (fun w => extChar (mkChar d hd_dvd j2) w) (Finset.mem_univ 1)).symm
          rw [hsplit1, extChar_one] at h0
          linear_combination h0
        rw [hsum, norm_neg, norm_one]
      -- Bound every remaining `j1 ∉ {j1_zero, j1_inv}` term by `√p` via `jacobiSum_norm`!
      let rest : Finset (Fin (2 * d)) := (Finset.univ.erase j1_zero).erase j1_inv
      have hrest_card : rest.card = 2 * (d - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hbrest : ∀ j1 ∈ rest,
          ‖mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
              extChar (mkChar d hd_dvd j2) (u - δ)‖ ≤ Real.sqrt p := by
        intro j1 hj1
        have hj1_ne_inv : j1 ≠ j1_inv := (Finset.mem_erase.mp hj1).1
        have hj1_ne_0 : j1 ≠ j1_zero := (Finset.mem_erase.mp (Finset.mem_erase.mp hj1).2).1
        have hψ_ne1 : mkChar (2 * d) h2d_dvd j1 ≠ 1 :=
          mt (hchar_eq_one_iff (2 * d) h2d_dvd j1).mp (fun h => hj1_ne_0 (Fin.ext h))
        have hψχ_ne1 : mkChar (2 * d) h2d_dvd j1 * mkChar d hd_dvd j2 ≠ 1 := by
          intro h1
          have hg1 : mkChar (2 * d) h2d_dvd j1 g * mkChar d hd_dvd j2 g = 1 := by
            simpa using congrArg (fun f : (ZMod p)ˣ →* ℂ => f g) h1
          have hdlog_g : (hdlog_ex g).choose = 1 :=
            pow_inj_of_lt_orderOf (by rw [hord_g]; exact (hdlog_ex g).choose_spec.1)
              (by rw [hord_g]; exact h1lt_pm1)
              (by simpa using (hdlog_ex g).choose_spec.2)
          change Complex.exp _ * Complex.exp _ = 1 at hg1
          rw [← Complex.exp_add, Complex.exp_eq_one_iff] at hg1
          rcases hg1 with ⟨n, hn⟩
          have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hsum_eq : (j1.1 : ℂ) + 2 * (j2.1 : ℂ) = (n : ℂ) * (2 * (d : ℂ)) := by
            have hmul := mul_left_cancel₀ hpi (by
              calc (2 * Real.pi * Complex.I) * (((j1.1 : ℂ) + 2 * (j2.1 : ℂ)) / (2 * (d : ℂ)))
                  = 2 * Real.pi * Complex.I * ((j1.1 * 1 : ℕ) : ℂ) / ((2 * d : ℕ) : ℂ) +
                    2 * Real.pi * Complex.I * ((j2.1 * 1 : ℕ) : ℂ) / (d : ℂ) := by
                      push_cast; field_simp [hd0]
                _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by simpa [hdlog_g] using hn
                _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring)
            exact (div_eq_iff (mul_ne_zero two_ne_zero hd0)).mp hmul
          have hsum_eq' : (((j1.1 : ℤ) + 2 * (j2.1 : ℤ) : ℤ) : ℂ) = ((n * (2 * (d : ℤ)) : ℤ) : ℂ) := by
            push_cast; exact hsum_eq
          have hsum_z : (j1.1 : ℤ) + 2 * (j2.1 : ℤ) = n * (2 * (d : ℤ)) := Int.cast_injective hsum_eq'
          -- Since `0 < j1.1 < 2d` and `0 < j2.1 < d`, `0 < j1.1 + 2 * j2.1 < 4d`, so `n = 1`!
          have hj1_pos : 0 < j1.1 := by
            by_contra h; exact hj1_ne_0 (Fin.ext (by change j1.1 = 0; omega))
          have hj1_lt : j1.1 < 2 * d := j1.2
          have hj2_lt : j2.1 < d := j2.2
          have hn1 : n = 1 := by nlinarith
          rw [hn1, one_mul] at hsum_z
          exact hj1_ne_inv (Fin.ext (by change j1.1 = 2 * (d - j2.1); omega))
        rw [norm_mul, char_norm_one, one_mul, sum_shift_eq_jacobiSum _ _ hδ0,
          norm_mul, norm_mul, extChar, dif_neg hδ0, char_norm_one,
          extChar, dif_neg (neg_ne_zero.mpr hδ0), char_norm_one, one_mul, one_mul,
          jacobiSum_norm hψ_ne1 hχ_ne1 hψχ_ne1]
      -- Combine the 3 parts via triangle inequality!
      have hsplit_j1 :
          ∑ j1 : Fin (2 * d),
            mkChar d hd_dvd j2 c⁻¹ *
              ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
                extChar (mkChar d hd_dvd j2) (u - δ) =
          (mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1_zero) u *
              extChar (mkChar d hd_dvd j2) (u - δ)) +
          (mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1_inv) u *
              extChar (mkChar d hd_dvd j2) (u - δ)) +
          ∑ j1 ∈ rest,
            mkChar d hd_dvd j2 c⁻¹ *
              ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
                extChar (mkChar d hd_dvd j2) (u - δ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1_zero)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1_inv⟩)]
        ring
      rw [hsplit_j1]
      calc ‖_ + _ + _‖
          ≤ ‖_ + _‖ + ‖∑ j1 ∈ rest, _‖ := norm_add_le _ _
        _ ≤ ‖_‖ + ‖_‖ + ∑ j1 ∈ rest, ‖_‖ := add_le_add (norm_add_le _ _) (norm_sum_le _ _)
        _ ≤ 1 + 1 + ∑ _j1 ∈ rest, Real.sqrt p :=
            add_le_add (add_le_add hb0 hbinv) (Finset.sum_le_sum hbrest)
        _ = 2 + (2 * (d - 1 : ℕ) : ℝ) * Real.sqrt p := by
            rw [Finset.sum_const, nsmul_eq_mul, hrest_card]; push_cast; ring
    have herase_card : (Finset.univ.erase j2_zero).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc ‖∑ j2 ∈ Finset.univ.erase j2_zero, _‖
        ≤ ∑ j2 ∈ Finset.univ.erase j2_zero, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j2 ∈ Finset.univ.erase j2_zero, (2 + (2 * (d - 1 : ℕ) : ℝ) * Real.sqrt p) :=
          Finset.sum_le_sum hj2_bound
      _ = (2 * (d - 1 : ℕ) + 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) := by
          rw [Finset.sum_const, nsmul_eq_mul, herase_card]; push_cast; ring
  -- Conclude `N_fin.card > 0` by reverse triangle inequality!
  have hNpos : 0 < N_fin.card := by
    by_contra h0
    have hcard0 : N_fin.card = 0 := by omega
    rw [hcard0, Nat.cast_zero, mul_zero, hsplit_j2, hmain] at hcount_eq
    have hnorm_eq : ‖((p - 1 : ℕ) : ℂ)‖ =
        ‖∑ j2 ∈ Finset.univ.erase j2_zero, ∑ j1 : Fin (2 * d),
          mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
              extChar (mkChar d hd_dvd j2) (u - δ)‖ := by
      have heq_neg : ((p - 1 : ℕ) : ℂ) = -(∑ j2 ∈ Finset.univ.erase j2_zero, ∑ j1 : Fin (2 * d),
          mkChar d hd_dvd j2 c⁻¹ *
            ∑ u : ZMod p, extChar (mkChar (2 * d) h2d_dvd j1) u *
              extChar (mkChar d hd_dvd j2) (u - δ)) := by
        linear_combination -hcount_eq
      rw [heq_neg, norm_neg]
    have hp1 : (1 : ℕ) ≤ p := hp_prime.one_le
    have hnorm_p : ‖((p - 1 : ℕ) : ℂ)‖ = (p - 1 : ℝ) := by
      calc ‖((p - 1 : ℕ) : ℂ)‖ = ((p - 1 : ℕ) : ℝ) := by simp
        _ = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hnorm_p] at hnorm_eq
    linarith [herr_bound]
  -- Extract `u ∈ N_fin` and build `m ∈ H`, `h ∈ H` with `m² - δ = c * h`!
  rcases Finset.card_pos.mp hNpos with ⟨u, hu_mem⟩
  rcases (Finset.mem_filter.mp hu_mem).2 with ⟨hu0, hud0, h2du, hdu_sub⟩
  rcases (hmemH2_iff (Units.mk0 u hu0)).mp h2du with ⟨m, hmH, hm2⟩
  let h : (ZMod p)ˣ := c⁻¹ * Units.mk0 (u - δ) hud0
  have hhH : h ∈ H := (hmemH_iff h).mpr hdu_sub
  refine ⟨m, hmH, h, hhH, ?_⟩
  have hm2_val : (m : ZMod p) ^ 2 = u := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hm2
  rw [hm2_val]
  have hch : c * h = Units.mk0 (u - δ) hud0 := by dsimp [h]; group
  exact (congrArg Units.val hch).symm

/-- **MAIN INFINITE-FAMILY THEOREM (INDEX-`d` FROBENIUS AND DIHEDRAL GROUPS)**:
For any odd `d ≥ 1` and any prime `p` with `4 * d ∣ p - 1` and
`(p - 1 : ℝ) > 2 * (d - 1) + 2 * (d - 1)^2 * Real.sqrt p`,
let `H ≤ (ZMod p)ˣ` be the unique subgroup of index `d` and `δ ∈ H \ H²` a non-square.
Then **BOTH** the index-`d` transitive Frobenius group `Aff2 p (Tcyc p δ H)`
**AND** its dihedral-projective twin `Aff2 p (Tdih p δ H)` admit exact
subgroup-anchored `(p, (p² - 1)/d, p)`-factorizations! -/
theorem index_d_frobenius_and_dihedral_factorization
    {d : ℕ} (hd_pos : 0 < d) (hd_odd : Odd d) (h4d : 4 * d ∣ p - 1)
    (H : Subgroup (ZMod p)ˣ) (hH_idx : H.index = d)
    (δ : ZMod p) (hδH : memNormNonSq H δ)
    (hthresh : (2 * (d - 1 : ℕ) + 2 * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) < (p - 1 : ℝ)) :
    HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ H)) p ∧
    HasSubgroupPmpFactorization (Aff2 p (Tdih p δ H)) p := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2_le : 2 ≤ p := hp_prime.two_le
  have h4 : p % 4 = 1 := by
    have h4' : 4 ∣ p - 1 := dvd_trans ⟨d, by ring⟩ h4d
    rcases h4' with ⟨k, hk⟩
    omega
  have hp2 : p ≠ 2 := by omega
  -- Since `H.index = d` is odd, `u^2 ∈ H → u ∈ H`!
  have hodd_sq : ∀ u : (ZMod p)ˣ, u ^ 2 ∈ H → u ∈ H := by
    intro u hu2
    -- In the quotient group `(ZMod p)ˣ ⧸ H` of odd order `d`, `(↑u)^2 = 1` implies `↑u = 1`!
    letI : Fintype ((ZMod p)ˣ ⧸ H) := Fintype.ofFinite _
    let q : (ZMod p)ˣ ⧸ H := (u : (ZMod p)ˣ ⧸ H)
    have hq2 : q ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hu2
    have hqd : q ^ d = 1 := by
      have hcard : Nat.card ((ZMod p)ˣ ⧸ H) = d := by
        simpa [Subgroup.index] using hH_idx
      rw [← hcard, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rcases hd_odd with ⟨m, rfl⟩
    have hq1 : q = 1 := by
      calc q = (q ^ 2) ^ m * q := by rw [hq2, one_pow, one_mul]
        _ = q ^ (2 * m + 1) := by rw [← pow_mul, pow_succ]
        _ = 1 := hqd
    exact (QuotientGroup.eq_one_iff u).mp hq1
  have hhit := jacobi_sum_coset_hitting hd_pos hd_odd h4d H hH_idx δ hδH hthresh
  rcases coset_scaling_rook_placement h4 H hodd_sq δ hδH hhit with ⟨σ, hσ⟩
  -- Take `z₀ = ⟨0, 1⟩ : QExt p δ`, whose norm is `-δ` (a non-square since `-1` is a square for `p ≡ 1 mod 4`!)
  let z₀ : QExt p δ := ⟨0, 1⟩
  have hz₀_ns : ¬ IsSquare (QExt.norm z₀) := by
    have hnorm : QExt.norm z₀ = (-1) * δ := by simp [QExt.norm, z₀]
    rw [hnorm]
    exact square_mul_nonsquare (by
      intro h; have := neg_eq_zero.mp h; exact one_ne_zero this)
      (neg_one_isSquare_of_mod_four h4) hδH.2
  apply norm_rook_gives_cyc_and_dih hp2 hδH.2 H ⟨δ, hδH⟩ z₀ hz₀_ns σ
  intro x
  have hnorm_eq : QExt.norm (⟨σ x - x * z₀.re, -x * z₀.im⟩ : QExt p δ) = σ x ^ 2 - δ * x ^ 2 := by
    simp [QExt.norm, z₀]
  rw [hnorm_eq]
  exact hσ x

end JacobiSums
end PmpFactorizations
