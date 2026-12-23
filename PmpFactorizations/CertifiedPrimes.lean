import PmpFactorizations.JacobiCoset

/-!
# Certified Rook-Placement Factorizations, Complete Index-3 & Proth Closures, and $Q_{16}$

Every finite certificate in this module is verified purely by kernel reduction
(zero `native_decide`, zero `sorry`, standard axioms only):

1. **10 New Sylow-`p²` Primes (`p ≡ 1 mod 4`):**
   `p ∈ {13, 17, 41, 53, 73, 89, 97, 113, 137, 193}` — certifying BOTH minimal
   transitive `p'`-subgroups `Tcyc` and `Tdih` of `GL(2, ZMod p)` for the
   Sylow 2-subgroup `H₂ = O₂((ZMod p)ˣ)`.
2. **Complete Index-3 Resolution (`all_primes_1_mod_12_index3`):**
   For **EVERY** prime `p ≡ 1 (mod 12)` (zero exceptions!), combining the
   Jacobi-sum theorem (`p ≥ 74`) with certified rook placements for
   `p ∈ {13, 37, 61, 73}`.
3. **Complete Fermat, Proth-3, and Proth-5 Closures:**
   * All Fermat primes `p = 2^a + 1` (`a ≥ 2`),
   * All Proth-3 primes `p = 3 · 2^a + 1` (`a ≥ 2`),
   * All Proth-5 primes `p = 5 · 2^a + 1` (`a ≥ 2`, via `p = 41`, `p = 641`, and `p ≥ 1042`).
4. **Kabenyuk's 2021 Question #1 (`p = 7, Q_16`) and `C_16`:**
   Explicit certified Index-2 Rook-Placement factorizations of `Aff2 7 Q_16`
   and `Aff2 7 C_16` (order 784).
-/

namespace PmpFactorizations

/-- The unique index-`d` subgroup of `(ZMod p)ˣ` (when `d ∣ p - 1`), defined as
`{ u : (ZMod p)ˣ | u ^ ((p - 1) / d) = 1 }`. -/
def indexSubgroup (p d : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ where
  carrier := { u | u ^ ((p - 1) / d) = 1 }
  mul_mem' := fun {a b} ha hb => by show (a * b) ^ _ = 1; rw [mul_pow, ha, hb, mul_one]
  one_mem' := one_pow _
  inv_mem' := fun {a} ha => by show a⁻¹ ^ _ = 1; rw [inv_pow, ha, inv_one]

lemma indexSubgroup_index (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (hdvd : d ∣ p - 1) :
    (indexSubgroup p d).index = d := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  let q := (p - 1) / d
  have hdq : d * q = p - 1 := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
  -- Bijection `Fin q → indexSubgroup p d` sending `k ↦ g ^ (d * k)`!
  let φ : Fin q → indexSubgroup p d := fun k =>
    ⟨g ^ (d * k.1), by
      show (g ^ (d * k.1)) ^ q = 1
      rw [← pow_mul, show d * k.1 * q = (d * q) * k.1 by ring, hdq, ← hord_g,
        pow_mul, pow_orderOf_eq_one, one_pow]⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro k1 k2 h
      have heq : g ^ (d * k1.1) = g ^ (d * k2.1) := congrArg Subtype.val h
      have h1lt : d * k1.1 < p - 1 := by
        calc d * k1.1 < d * q := Nat.mul_lt_mul_of_pos_left k1.2 hd
          _ = p - 1 := hdq
      have h2lt : d * k2.1 < p - 1 := by
        calc d * k2.1 < d * q := Nat.mul_lt_mul_of_pos_left k2.2 hd
          _ = p - 1 := hdq
      have hmul_eq : d * k1.1 = d * k2.1 :=
        pow_inj_of_lt_orderOf (by rw [hord_g]; exact h1lt) (by rw [hord_g]; exact h2lt) heq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd hmul_eq)
    · rintro ⟨u, hu⟩
      have hg1 : g ^ (p - 1) = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one g
      have hpow_mod : ∀ n : ℕ, g ^ (n % (p - 1)) = g ^ n := by
        intro n
        have hdm : (p - 1) * (n / (p - 1)) + n % (p - 1) = n := Nat.div_add_mod n (p - 1)
        conv_rhs => rw [← hdm, pow_add, pow_mul, hg1, one_pow, one_mul]
      have hex_r : ∃ r < p - 1, g ^ r = u := by
        rcases hg u with ⟨m, hm⟩
        change g ^ m = u at hm
        have hpm1_pos : 0 < p - 1 := by omega
        cases m with
        | ofNat n =>
            refine ⟨n % (p - 1), Nat.mod_lt n hpm1_pos, ?_⟩
            rw [hpow_mod]; simpa using hm
        | negSucc n =>
            let t := (n + 1) * (p - 2)
            refine ⟨t % (p - 1), Nat.mod_lt t hpm1_pos, ?_⟩
            rw [hpow_mod]
            have hinv : g ^ (n + 1) * g ^ t = 1 := by
              rw [← pow_add]
              have heq : n + 1 + t = (p - 1) * (n + 1) := by
                dsimp only [t]
                have hp1 : p - 1 = (p - 2) + 1 := by omega
                rw [hp1]; ring
              rw [heq, pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
            rw [← hm, zpow_negSucc]
            exact (inv_eq_of_mul_eq_one_right hinv).symm
      rcases hex_r with ⟨r, hr_lt, hgr⟩
      have huq : g ^ (r * q) = 1 := by
        rw [pow_mul, hgr]; exact hu
      have hdvd_rq := orderOf_dvd_of_pow_eq_one huq
      rw [hord_g, ← hdq] at hdvd_rq
      have hd_r : d ∣ r := (Nat.mul_dvd_mul_iff_right hq_pos).mp hdvd_rq
      rcases hd_r with ⟨k, hk⟩
      have hk_lt : k < q := by
        have : d * k < d * q := by rw [← hk, hdq]; exact hr_lt
        exact Nat.lt_of_mul_lt_mul_left this
      refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
      show g ^ (d * k) = u
      rw [← hk, hgr]
  have hHcard : Nat.card (indexSubgroup p d) = q := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hφ_bij, Fintype.card_fin]
  have hlag := Subgroup.card_mul_index (indexSubgroup p d)
  rw [hHcard, Nat.card_eq_fintype_card, hcard_u, ← hdq] at hlag
  exact Nat.eq_of_mul_eq_mul_left hq_pos (by linarith)

/-- For any odd `d ∣ p - 1`, `indexSubgroup p d` always contains a non-square `δ`
(namely `g ^ d` for a generator `g` of `(ZMod p)ˣ`). -/
lemma exists_nonsquare_in_indexSubgroup (p d : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hd_odd : Odd d) (hdvd : d ∣ p - 1) :
    ∃ δ : ZMod p, memNormNonSq (indexSubgroup p d) δ := by
  have hp_prime : Nat.Prime p := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨((g ^ d : (ZMod p)ˣ) : ZMod p), ⟨g ^ d, rfl, ?_⟩, ?_⟩
  · show (g ^ d) ^ ((p - 1) / d) = 1
    rw [← pow_mul, Nat.mul_div_cancel' hdvd, ← hord_g, pow_orderOf_eq_one]
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact (g ^ d).ne_zero hr
    let ur : (ZMod p)ˣ := Units.mk0 r hr0
    rcases hg ur with ⟨k, hk⟩
    change g ^ k = ur at hk
    have hpow_eq : g ^ (d : ℤ) = g ^ (2 * k) := by
      apply Units.ext
      rw [zpow_natCast, show 2 * k = k + k by ring, zpow_add, hk]
      simpa [ur] using hr
    have hz : g ^ ((d : ℤ) - 2 * k) = 1 := by
      rw [zpow_sub, hpow_eq, mul_inv_cancel]
    have hdvd_p := orderOf_dvd_zpow hz
    rw [hord_g] at hdvd_p
    have h2_p : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
      have := hp_prime.odd_of_ne_two hp2
      rcases this with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have h2_diff : (2 : ℤ) ∣ ((d : ℤ) - 2 * k) := dvd_trans h2_p hdvd_p
    have h2_d : (2 : ℤ) ∣ (d : ℤ) := by
      have : (d : ℤ) = ((d : ℤ) - 2 * k) + 2 * k := by ring
      rw [this]; exact dvd_add h2_diff ⟨k, rfl⟩
    rcases hd_odd with ⟨m, rfl⟩
    rcases h2_d with ⟨q, hq⟩
    omega

/-- Fuel-based binary modular exponentiation on `Nat` (kernel-transparent). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | _ + 1, _, 0, _ => 1
  | fuel + 1, base, exp, m =>
      let half := powModFuel fuel ((base * base) % m) (exp / 2) m
      if exp % 2 == 1 then (base * half) % m else half

lemma powModFuel_cast (p : ℕ) [Fact p.Prime] :
    ∀ fuel base exp : ℕ, exp < 2 ^ fuel →
      ((powModFuel fuel base exp p : ℕ) : ZMod p) = ((base : ZMod p) ^ exp) := by
  intro fuel
  induction fuel with
  | zero =>
      intro base exp hexp
      have h0 : exp = 0 := by omega
      subst h0; simp [powModFuel]
  | succ f ih =>
      intro base exp hexp
      cases exp with
      | zero => simp [powModFuel]
      | succ e =>
          simp only [powModFuel]
          have hhalf_lt : (e + 1) / 2 < 2 ^ f := by
            have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
            omega
          have hih := ih ((base * base) % p) ((e + 1) / 2) hhalf_lt
          have hsq : (((base * base) % p : ℕ) : ZMod p) = (base : ZMod p) ^ 2 := by
            rw [ZMod.natCast_mod]; push_cast; ring
          rw [hsq, ← pow_mul] at hih
          by_cases hodd : (e + 1) % 2 == 1
          · rw [if_pos hodd, ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_succ']
            have hrem : (e + 1) % 2 = 1 := by simpa using hodd
            congr 1; omega
          · rw [if_neg hodd, hih]
            have hrem : (e + 1) % 2 = 0 := by
              have : (e + 1) % 2 ≠ 1 := by simpa using hodd
              omega
            congr 1; omega

/-- Euler's criterion (non-square direction): `x ^ ((p - 1) / 2) = -1 → ¬ IsSquare x`. -/
lemma not_isSquare_of_euler {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {x : ZMod p}
    (hx : x ^ ((p - 1) / 2) = -1) : ¬ IsSquare x := by
  rintro ⟨r, rfl⟩
  have hp_prime : Nat.Prime p := Fact.out
  have h2dvd : 2 ∣ p - 1 := by
    rcases hp_prime.odd_of_ne_two hp2 with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hr0 : r ≠ 0 := by
    intro h0
    have hpos : 0 < (p - 1) / 2 := by have := hp_prime.two_le; omega
    rw [h0, zero_mul, zero_pow hpos.ne'] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hpow : (r * r) ^ ((p - 1) / 2) = r ^ (p - 1) := by
    rw [← sq, ← pow_mul, Nat.mul_div_cancel' h2dvd]
  rw [hpow, ZMod.pow_card_sub_one_eq_one hr0] at hx
  have h2z : (2 : ZMod p) = 0 := by
    have : (1 : ZMod p) + 1 = 0 := by linear_combination hx
    simpa [one_add_one_eq_two] using this
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hge : 2 ≤ p := hp_prime.two_le
  omega

/-- Pure structural lookup in a `List ℕ` (default `0`). -/
def getNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getNat xs n

/-- Fuel-based balanced binary-tree checker over `[lo, hi)`. -/
def allRangeFuel : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, f => if hi ≤ lo then true else f lo
  | fuel + 1, lo, hi, f =>
      if hi ≤ lo then true
      else if lo + 1 == hi then f lo
      else
        let mid := (lo + hi) / 2
        allRangeFuel fuel lo mid f && allRangeFuel fuel mid hi f

lemma allRangeFuel_spec :
    ∀ fuel lo hi (f : ℕ → Bool),
      allRangeFuel fuel lo hi f = true →
      hi - lo ≤ 2 ^ fuel →
      ∀ x, lo ≤ x → x < hi → f x = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi f htrue hlen x hlo hhi
      simp only [allRangeFuel] at htrue
      have hnotle : ¬ hi ≤ lo := by omega
      rw [if_neg hnotle] at htrue
      have hxeq : x = lo := by omega
      rwa [hxeq]
  | succ k ih =>
      intro lo hi f htrue hlen x hlo hhi
      simp only [allRangeFuel] at htrue
      have hnotle : ¬ hi ≤ lo := by omega
      rw [if_neg hnotle] at htrue
      by_cases h1 : lo + 1 == hi
      · rw [if_pos h1] at htrue
        have hlo_eq : x = lo := by
          have : lo + 1 = hi := by simpa using h1
          omega
        rwa [hlo_eq]
      · rw [if_neg h1] at htrue
        have hne : lo + 1 ≠ hi := by simpa using h1
        have hboth := Bool.and_eq_true_iff.mp htrue
        let mid := (lo + hi) / 2
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        by_cases hlt : x < mid
        · exact ih lo mid f hboth.1 (by dsimp [mid]; omega) x hlo hlt
        · exact ih mid hi f hboth.2 (by dsimp [mid]; omega) x (by omega) hhi

/-- Boolean checker for a norm rook-placement certificate `(p, d, δ, u, v, fwd, inv)`. -/
def checkNormCert (p d δ u v : ℕ) (fwd inv : List ℕ) : Bool :=
  let expH := (p - 1) / d
  let expE := (p - 1) / 2
  let n0 := ((u * u) % p + p - (δ * ((v * v) % p)) % p) % p
  (powModFuel 12 δ expE p == p - 1) &&
  (powModFuel 12 δ expH p == 1) &&
  (powModFuel 12 n0 expE p == p - 1) &&
  allRangeFuel 9 0 p (fun x =>
    let y := getNat fwd x
    let xi := getNat inv x
    let diff := (y + p - (u * x) % p) % p
    let q := ((diff * diff) % p + p - ((δ * ((v * v) % p)) % p * ((x * x) % p)) % p) % p
    (y < p) && (xi < p) &&
    (getNat inv y == x) && (getNat fwd xi == x) &&
    (q != 0) && (powModFuel 12 q expH p == 1))

/-- Master bridge theorem: a kernel-checked `checkNormCert` proves subgroup-anchored
`(p, |T|, p)`-factorizations for BOTH `Tcyc` and `Tdih` with subgroup `indexSubgroup p d`! -/
theorem norm_cert_gives_factorizations
    (p d δ u v : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp_lt : p ≤ 512)
    (fwd inv : List ℕ)
    (hcheck : checkNormCert p d δ u v fwd inv = true) :
    HasSubgroupPmpFactorization (Aff2 p (Tcyc p (δ : ZMod p) (indexSubgroup p d))) p ∧
    HasSubgroupPmpFactorization (Aff2 p (Tdih p (δ : ZMod p) (indexSubgroup p d))) p := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hexpH_lt : (p - 1) / d < 2 ^ 12 := by
    have : (p - 1) / d ≤ p - 1 := Nat.div_le_self _ _
    omega
  have hexpE_lt : (p - 1) / 2 < 2 ^ 12 := by omega
  simp only [checkNormCert, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hδE, hδH⟩, hn0E⟩, hall⟩
  have hneg1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp_prime.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  -- `δ` is a non-square!
  have hδ_euler : (δ : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [← powModFuel_cast p 12 δ ((p - 1) / 2) hexpE_lt, hδE, hneg1]
  have hδ_ns : ¬ IsSquare (δ : ZMod p) := not_isSquare_of_euler hp2 hδ_euler
  -- `δ ∈ indexSubgroup p d`!
  have hδ_ne0 : (δ : ZMod p) ≠ 0 := fun h0 => hδ_ns ⟨0, by simp [h0]⟩
  have hδ_powH : (δ : ZMod p) ^ ((p - 1) / d) = 1 := by
    rw [← powModFuel_cast p 12 δ ((p - 1) / d) hexpH_lt, hδH]; simp
  have hδ_mem : memNormNonSq (indexSubgroup p d) (δ : ZMod p) :=
    ⟨⟨Units.mk0 (δ : ZMod p) hδ_ne0, rfl, by
      show (Units.mk0 (δ : ZMod p) hδ_ne0) ^ ((p - 1) / d) = 1
      apply Units.ext; simpa [Units.val_pow_eq_pow_val] using hδ_powH⟩, hδ_ns⟩
  -- `z₀ = ⟨u, v⟩` has non-square norm `n0`!
  let z₀ : QExt p (δ : ZMod p) := ⟨(u : ZMod p), (v : ZMod p)⟩
  have hn0_cast : (((((u * u) % p + p - (δ * ((v * v) % p)) % p) % p) : ℕ) : ZMod p) =
      QExt.norm z₀ := by
    have hle : (δ * ((v * v) % p)) % p ≤ (u * u) % p + p := by
      have := Nat.mod_lt (δ * ((v * v) % p)) hp_pos; omega
    simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      Nat.cast_mul, QExt.norm, z₀, sq]
  have hz₀_ns : ¬ IsSquare (QExt.norm z₀) := by
    apply not_isSquare_of_euler hp2
    rw [← hn0_cast, ← powModFuel_cast p 12 _ ((p - 1) / 2) hexpE_lt, hn0E, hneg1]
  -- Extract per-`x` verification from `allRangeFuel_spec`!
  have hx_ok : ∀ x : ℕ, x < p →
      let y := getNat fwd x
      let xi := getNat inv x
      let diff := (y + p - (u * x) % p) % p
      let q := ((diff * diff) % p + p - ((δ * ((v * v) % p)) % p * ((x * x) % p)) % p) % p
      y < p ∧ xi < p ∧ getNat inv y = x ∧ getNat fwd xi = x ∧
      q ≠ 0 ∧ powModFuel 12 q ((p - 1) / d) p = 1 := by
    intro x hx
    have hspec := allRangeFuel_spec 9 0 p _ hall (by omega) x (Nat.zero_le x) hx
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hspec
    exact ⟨hspec.1.1.1.1.1, hspec.1.1.1.1.2, hspec.1.1.1.2, hspec.1.1.2, hspec.1.2, hspec.2⟩
  -- Build bijection `σ : ZMod p ≃ ZMod p` from `fwd` and `inv`!
  let σ : ZMod p ≃ ZMod p :=
    { toFun := fun x => (getNat fwd x.val : ZMod p)
      invFun := fun y => (getNat inv y.val : ZMod p)
      left_inv := fun x => by
        dsimp only
        have hx := hx_ok x.val (ZMod.val_lt x)
        have hval : ((getNat fwd x.val : ZMod p)).val = getNat fwd x.val :=
          ZMod.val_natCast_of_lt hx.1
        rw [hval, hx.2.2.1, ZMod.natCast_zmod_val]
      right_inv := fun y => by
        dsimp only
        have hy := hx_ok y.val (ZMod.val_lt y)
        have hval : ((getNat inv y.val : ZMod p)).val = getNat inv y.val :=
          ZMod.val_natCast_of_lt hy.2.1
        rw [hval, hy.2.2.2.1, ZMod.natCast_zmod_val] }
  apply norm_rook_gives_cyc_and_dih hp2 hδ_ns (indexSubgroup p d) ⟨(δ : ZMod p), hδ_mem⟩ z₀ hz₀_ns σ
  intro x
  have hx := hx_ok x.val (ZMod.val_lt x)
  let y := getNat fwd x.val
  let diff := (y + p - (u * x.val) % p) % p
  let q := ((diff * diff) % p + p - ((δ * ((v * v) % p)) % p * ((x.val * x.val) % p)) % p) % p
  have hdiff_cast : (diff : ZMod p) = σ x - x * z₀.re := by
    have hle : (u * x.val) % p ≤ y + p := by
      have := Nat.mod_lt (u * x.val) hp_pos; omega
    have hσx : σ x = (y : ZMod p) := rfl
    have hzre : z₀.re = (u : ZMod p) := rfl
    rw [hσx, hzre]
    dsimp only [diff]
    rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hq_cast : (q : ZMod p) = QExt.norm (⟨σ x - x * z₀.re, -x * z₀.im⟩ : QExt p (δ : ZMod p)) := by
    have hle : ((δ * ((v * v) % p)) % p * ((x.val * x.val) % p)) % p ≤ (diff * diff) % p + p := by
      have := Nat.mod_lt ((δ * ((v * v) % p)) % p * ((x.val * x.val) % p)) hp_pos; omega
    dsimp only [q]
    rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, hdiff_cast,
      Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
    simp only [QExt.norm, z₀]; ring
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    have hq_lt : q < p := Nat.mod_lt _ hp_pos
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hx.2.2.2.2.1 (Nat.eq_zero_of_dvd_of_lt hdvd hq_lt)
  have hq_pow : (q : ZMod p) ^ ((p - 1) / d) = 1 := by
    rw [← powModFuel_cast p 12 q ((p - 1) / d) hexpH_lt, hx.2.2.2.2.2]; simp
  rw [← hq_cast]
  exact ⟨Units.mk0 (q : ZMod p) hq_ne0, rfl, by
    show (Units.mk0 (q : ZMod p) hq_ne0) ^ ((p - 1) / d) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using hq_pow⟩

/-!
## Section 1: 10 Certified Sylow-$p^2$ Primes ($p \equiv 1 \pmod 4$)
-/

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
def certFwd_13 : List ℕ := [5, 2, 8, 12, 11, 10, 6, 7, 3, 9, 1, 4, 0]
def certInv_13 : List ℕ := [12, 10, 1, 8, 11, 0, 6, 7, 2, 9, 5, 4, 3]
theorem cert_sylow_p13 :
    HasSubgroupPmpFactorization (Aff2 13 (Tcyc 13 (8 : ZMod 13) (indexSubgroup 13 3))) 13 ∧
    HasSubgroupPmpFactorization (Aff2 13 (Tdih 13 (8 : ZMod 13) (indexSubgroup 13 3))) 13 :=
  norm_cert_gives_factorizations 13 3 8 1 2 (by decide) (by decide) certFwd_13 certInv_13 (by decide)

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
def certFwd_17 : List ℕ := [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
def certInv_17 : List ℕ := [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
theorem cert_sylow_p17 :
    HasSubgroupPmpFactorization (Aff2 17 (Tcyc 17 (3 : ZMod 17) (indexSubgroup 17 1))) 17 ∧
    HasSubgroupPmpFactorization (Aff2 17 (Tdih 17 (3 : ZMod 17) (indexSubgroup 17 1))) 17 :=
  norm_cert_gives_factorizations 17 1 3 0 1 (by decide) (by decide) certFwd_17 certInv_17 (by decide)

instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩
def certFwd_41 : List ℕ := [3, 35, 32, 30, 21, 10, 14, 16, 13, 33, 27, 1, 17, 38, 39, 4, 19, 9, 31, 20, 26, 7, 11, 40, 37, 25, 34, 2, 29, 23, 36, 12, 28, 22, 5, 24, 15, 6, 18, 8, 0]
def certInv_41 : List ℕ := [40, 11, 27, 0, 15, 34, 37, 21, 39, 17, 5, 22, 31, 8, 6, 36, 7, 12, 38, 16, 19, 4, 33, 29, 35, 25, 20, 10, 32, 28, 3, 18, 2, 9, 26, 1, 30, 24, 13, 14, 23]
theorem cert_sylow_p41 :
    HasSubgroupPmpFactorization (Aff2 41 (Tcyc 41 (27 : ZMod 41) (indexSubgroup 41 5))) 41 ∧
    HasSubgroupPmpFactorization (Aff2 41 (Tdih 41 (27 : ZMod 41) (indexSubgroup 41 5))) 41 :=
  norm_cert_gives_factorizations 41 5 27 0 1 (by decide) (by decide) certFwd_41 certInv_41 (by decide)

instance : Fact (Nat.Prime 53) := ⟨by norm_num⟩
def certFwd_53 : List ℕ := [1, 2, 23, 14, 32, 45, 4, 13, 44, 43, 5, 38, 27, 24, 6, 18, 20, 22, 9, 16, 50, 28, 40, 46, 17, 47, 42, 11, 8, 19, 7, 29, 39, 10, 12, 33, 31, 34, 41, 37, 51, 26, 15, 48, 25, 21, 52, 49, 35, 3, 36, 30, 0]
def certInv_53 : List ℕ := [52, 0, 1, 49, 6, 10, 14, 30, 28, 18, 33, 27, 34, 7, 3, 42, 19, 24, 15, 29, 16, 45, 17, 2, 13, 44, 41, 12, 21, 31, 51, 36, 4, 35, 37, 48, 50, 39, 11, 32, 22, 38, 26, 9, 8, 5, 23, 25, 43, 47, 20, 40, 46]
theorem cert_sylow_p53 :
    HasSubgroupPmpFactorization (Aff2 53 (Tcyc 53 (30 : ZMod 53) (indexSubgroup 53 13))) 53 ∧
    HasSubgroupPmpFactorization (Aff2 53 (Tdih 53 (30 : ZMod 53) (indexSubgroup 53 13))) 53 :=
  norm_cert_gives_factorizations 53 13 30 1 17 (by decide) (by decide) certFwd_53 certInv_53 (by decide)

instance : Fact (Nat.Prime 73) := ⟨by norm_num⟩
def certFwd_73 : List ℕ := [72, 3, 50, 63, 25, 70, 51, 58, 22, 15, 14, 19, 32, 38, 34, 17, 55, 49, 44, 36, 62, 21, 7, 43, 24, 37, 61, 8, 41, 39, 40, 16, 12, 53, 67, 54, 29, 66, 9, 2, 42, 47, 5, 27, 57, 26, 65, 45, 13, 52, 20, 31, 64, 11, 60, 10, 69, 71, 59, 46, 1, 28, 18, 30, 56, 35, 68, 33, 48, 6, 4, 23, 0]
def certInv_73 : List ℕ := [72, 60, 39, 1, 70, 42, 69, 22, 27, 38, 55, 53, 32, 48, 10, 9, 31, 15, 62, 11, 50, 21, 8, 71, 24, 4, 45, 43, 61, 36, 63, 51, 12, 67, 14, 65, 19, 25, 13, 29, 30, 28, 40, 23, 18, 47, 59, 41, 68, 17, 2, 6, 49, 33, 35, 16, 64, 44, 7, 58, 54, 26, 20, 3, 52, 46, 37, 34, 66, 56, 5, 57, 0]
theorem cert_sylow_p73 :
    HasSubgroupPmpFactorization (Aff2 73 (Tcyc 73 (10 : ZMod 73) (indexSubgroup 73 9))) 73 ∧
    HasSubgroupPmpFactorization (Aff2 73 (Tdih 73 (10 : ZMod 73) (indexSubgroup 73 9))) 73 :=
  norm_cert_gives_factorizations 73 9 10 0 1 (by decide) (by decide) certFwd_73 certInv_73 (by decide)

instance : Fact (Nat.Prime 89) := ⟨by norm_num⟩
def certFwd_89 : List ℕ := [37, 83, 17, 11, 71, 15, 3, 32, 12, 39, 34, 81, 60, 73, 77, 6, 36, 88, 53, 69, 84, 21, 38, 9, 24, 47, 87, 19, 31, 2, 46, 57, 79, 26, 8, 41, 43, 82, 4, 62, 85, 40, 78, 86, 22, 55, 42, 54, 49, 44, 23, 76, 45, 58, 48, 63, 59, 50, 52, 25, 18, 66, 75, 64, 29, 65, 70, 51, 14, 80, 20, 30, 35, 28, 74, 13, 72, 16, 67, 68, 61, 27, 33, 7, 1, 56, 10, 5, 0]
def certInv_89 : List ℕ := [88, 84, 29, 6, 38, 87, 15, 83, 34, 23, 86, 3, 8, 75, 68, 5, 77, 2, 60, 27, 70, 21, 44, 50, 24, 59, 33, 81, 73, 64, 71, 28, 7, 82, 10, 72, 16, 0, 22, 9, 41, 35, 46, 36, 49, 52, 30, 25, 54, 48, 57, 67, 58, 18, 47, 45, 85, 31, 53, 56, 12, 80, 39, 55, 63, 65, 61, 78, 79, 19, 66, 4, 76, 13, 74, 62, 51, 14, 42, 32, 69, 11, 37, 1, 20, 40, 43, 26, 17]
theorem cert_sylow_p89 :
    HasSubgroupPmpFactorization (Aff2 89 (Tcyc 89 (37 : ZMod 89) (indexSubgroup 89 11))) 89 ∧
    HasSubgroupPmpFactorization (Aff2 89 (Tdih 89 (37 : ZMod 89) (indexSubgroup 89 11))) 89 :=
  norm_cert_gives_factorizations 89 11 37 0 1 (by decide) (by decide) certFwd_89 certInv_89 (by decide)

instance : Fact (Nat.Prime 97) := ⟨by norm_num⟩
def certFwd_97 : List ℕ := [96, 47, 87, 86, 94, 79, 39, 53, 65, 89, 81, 67, 64, 54, 74, 78, 28, 69, 25, 63, 76, 83, 61, 80, 88, 57, 73, 19, 50, 58, 5, 71, 77, 35, 26, 82, 62, 93, 1, 84, 68, 48, 55, 72, 36, 45, 6, 20, 92, 90, 23, 56, 43, 91, 21, 29, 60, 2, 85, 70, 42, 17, 95, 59, 46, 52, 30, 14, 49, 44, 8, 66, 41, 9, 38, 75, 51, 37, 16, 15, 24, 31, 10, 33, 3, 18, 40, 32, 34, 11, 12, 27, 22, 13, 4, 7, 0]
def certInv_97 : List ℕ := [96, 38, 57, 84, 94, 30, 46, 95, 70, 73, 82, 89, 90, 93, 67, 79, 78, 61, 85, 27, 47, 54, 92, 50, 80, 18, 34, 91, 16, 55, 66, 81, 87, 83, 88, 33, 44, 77, 74, 6, 86, 72, 60, 52, 69, 45, 64, 1, 41, 68, 28, 76, 65, 7, 13, 42, 51, 25, 29, 63, 56, 22, 36, 19, 12, 8, 71, 11, 40, 17, 59, 31, 43, 26, 14, 75, 20, 32, 15, 5, 23, 10, 35, 21, 39, 58, 3, 2, 24, 9, 49, 53, 48, 37, 4, 62, 0]
theorem cert_sylow_p97 :
    HasSubgroupPmpFactorization (Aff2 97 (Tcyc 97 (28 : ZMod 97) (indexSubgroup 97 3))) 97 ∧
    HasSubgroupPmpFactorization (Aff2 97 (Tdih 97 (28 : ZMod 97) (indexSubgroup 97 3))) 97 :=
  norm_cert_gives_factorizations 97 3 28 0 1 (by decide) (by decide) certFwd_97 certInv_97 (by decide)

instance : Fact (Nat.Prime 113) := ⟨by norm_num⟩
def certFwd_113 : List ℕ := [15, 19, 35, 94, 101, 9, 65, 68, 100, 81, 48, 5, 30, 36, 98, 102, 57, 46, 110, 73, 51, 13, 56, 23, 10, 47, 26, 45, 72, 53, 85, 95, 33, 44, 70, 28, 27, 34, 109, 104, 67, 111, 75, 82, 103, 63, 62, 107, 84, 93, 105, 89, 40, 77, 92, 54, 29, 74, 52, 78, 87, 96, 66, 97, 20, 108, 80, 86, 50, 99, 31, 2, 106, 32, 8, 91, 71, 37, 6, 11, 60, 18, 88, 79, 112, 24, 90, 69, 61, 14, 16, 21, 76, 39, 38, 17, 4, 42, 59, 58, 64, 43, 83, 1, 49, 3, 55, 7, 12, 25, 41, 22, 0]
def certInv_113 : List ℕ := [112, 103, 71, 105, 96, 11, 78, 107, 74, 5, 24, 79, 108, 21, 89, 0, 90, 95, 81, 1, 64, 91, 111, 23, 85, 109, 26, 36, 35, 56, 12, 70, 73, 32, 37, 2, 13, 77, 94, 93, 52, 110, 97, 101, 33, 27, 17, 25, 10, 104, 68, 20, 58, 29, 55, 106, 22, 16, 99, 98, 80, 88, 46, 45, 100, 6, 62, 40, 7, 87, 34, 76, 28, 19, 57, 42, 92, 53, 59, 83, 66, 9, 43, 102, 48, 30, 67, 60, 82, 51, 86, 75, 54, 49, 3, 31, 61, 63, 14, 69, 8, 4, 15, 44, 39, 50, 72, 47, 65, 38, 18, 41, 84]
theorem cert_sylow_p113 :
    HasSubgroupPmpFactorization (Aff2 113 (Tcyc 113 (40 : ZMod 113) (indexSubgroup 113 7))) 113 ∧
    HasSubgroupPmpFactorization (Aff2 113 (Tdih 113 (40 : ZMod 113) (indexSubgroup 113 7))) 113 :=
  norm_cert_gives_factorizations 113 7 40 0 1 (by decide) (by decide) certFwd_113 certInv_113 (by decide)

instance : Fact (Nat.Prime 137) := ⟨by norm_num⟩
def certFwd_137 : List ℕ := [1, 111, 59, 122, 22, 42, 98, 90, 135, 76, 123, 121, 112, 26, 37, 53, 110, 113, 60, 20, 84, 17, 102, 101, 33, 120, 130, 71, 67, 126, 136, 114, 51, 34, 56, 83, 44, 3, 128, 12, 108, 2, 35, 70, 86, 4, 38, 36, 49, 31, 9, 91, 73, 13, 82, 41, 119, 117, 69, 132, 88, 8, 57, 25, 28, 115, 74, 78, 79, 68, 118, 63, 95, 27, 18, 80, 129, 116, 15, 46, 72, 66, 24, 61, 6, 58, 29, 89, 32, 48, 62, 105, 131, 97, 85, 87, 107, 21, 77, 16, 134, 93, 54, 81, 92, 50, 47, 124, 99, 45, 23, 127, 55, 104, 133, 40, 11, 10, 109, 125, 64, 106, 30, 100, 52, 94, 103, 14, 7, 75, 43, 39, 5, 65, 96, 19, 0]
def certInv_137 : List ℕ := [136, 0, 41, 37, 45, 132, 84, 128, 61, 50, 117, 116, 39, 53, 127, 78, 99, 21, 74, 135, 19, 97, 4, 110, 82, 63, 13, 73, 64, 86, 122, 49, 88, 24, 33, 42, 47, 14, 46, 131, 115, 55, 5, 130, 36, 109, 79, 106, 89, 48, 105, 32, 124, 15, 102, 112, 34, 62, 85, 2, 18, 83, 90, 71, 120, 133, 81, 28, 69, 58, 43, 27, 80, 52, 66, 129, 9, 98, 67, 68, 75, 103, 54, 35, 20, 94, 44, 95, 60, 87, 7, 51, 104, 101, 125, 72, 134, 93, 6, 108, 123, 23, 22, 126, 113, 91, 121, 96, 40, 118, 16, 1, 12, 17, 31, 65, 77, 57, 70, 56, 25, 11, 3, 10, 107, 119, 29, 111, 38, 76, 26, 92, 59, 114, 100, 8, 30]
theorem cert_sylow_p137 :
    HasSubgroupPmpFactorization (Aff2 137 (Tcyc 137 (127 : ZMod 137) (indexSubgroup 137 17))) 137 ∧
    HasSubgroupPmpFactorization (Aff2 137 (Tdih 137 (127 : ZMod 137) (indexSubgroup 137 17))) 137 :=
  norm_cert_gives_factorizations 137 17 127 0 1 (by decide) (by decide) certFwd_137 certInv_137 (by decide)

instance : Fact (Nat.Prime 193) := ⟨by norm_num⟩
def certFwd_193 : List ℕ := [117, 133, 184, 141, 126, 109, 192, 54, 42, 154, 82, 191, 96, 167, 125, 187, 175, 164, 165, 159, 108, 1, 185, 142, 168, 111, 132, 183, 157, 160, 71, 155, 118, 145, 78, 189, 79, 30, 106, 134, 177, 182, 120, 123, 114, 179, 171, 150, 166, 190, 152, 162, 51, 73, 186, 173, 104, 91, 188, 169, 147, 92, 156, 47, 176, 181, 163, 57, 29, 58, 81, 137, 119, 161, 93, 7, 138, 146, 99, 97, 130, 158, 76, 113, 178, 149, 115, 127, 131, 110, 101, 103, 172, 129, 135, 70, 43, 143, 121, 48, 170, 87, 84, 94, 139, 86, 174, 124, 62, 102, 63, 85, 32, 116, 53, 180, 75, 40, 36, 136, 144, 83, 128, 122, 90, 95, 49, 153, 151, 44, 74, 105, 19, 27, 148, 100, 107, 23, 112, 56, 89, 17, 16, 88, 69, 52, 35, 14, 34, 65, 6, 140, 55, 68, 39, 77, 98, 26, 59, 8, 72, 37, 28, 66, 20, 60, 64, 45, 46, 61, 21, 80, 31, 41, 67, 25, 50, 12, 13, 24, 11, 38, 2, 33, 22, 4, 3, 15, 18, 9, 10, 5, 0]
def certInv_193 : List ℕ := [192, 21, 182, 186, 185, 191, 150, 75, 159, 189, 190, 180, 177, 178, 147, 187, 142, 141, 188, 132, 164, 170, 184, 137, 179, 175, 157, 133, 162, 68, 37, 172, 112, 183, 148, 146, 118, 161, 181, 154, 117, 173, 8, 96, 129, 167, 168, 63, 99, 126, 176, 52, 145, 114, 7, 152, 139, 67, 69, 158, 165, 169, 108, 110, 166, 149, 163, 174, 153, 144, 95, 30, 160, 53, 130, 116, 82, 155, 34, 36, 171, 70, 10, 121, 102, 111, 105, 101, 143, 140, 124, 57, 61, 74, 103, 125, 12, 79, 156, 78, 135, 90, 109, 91, 56, 131, 38, 136, 20, 5, 89, 25, 138, 83, 44, 86, 113, 0, 32, 72, 42, 98, 123, 43, 107, 14, 4, 87, 122, 93, 80, 88, 26, 1, 39, 94, 119, 71, 76, 104, 151, 3, 23, 97, 120, 33, 77, 60, 134, 85, 47, 128, 50, 127, 9, 31, 62, 28, 81, 19, 29, 73, 51, 66, 17, 18, 48, 13, 24, 59, 100, 46, 92, 55, 106, 16, 64, 40, 84, 45, 115, 65, 41, 27, 2, 22, 54, 15, 58, 35, 49, 11, 6]
theorem cert_sylow_p193 :
    HasSubgroupPmpFactorization (Aff2 193 (Tcyc 193 (125 : ZMod 193) (indexSubgroup 193 3))) 193 ∧
    HasSubgroupPmpFactorization (Aff2 193 (Tdih 193 (125 : ZMod 193) (indexSubgroup 193 3))) 193 :=
  norm_cert_gives_factorizations 193 3 125 0 1 (by decide) (by decide) certFwd_193 certInv_193 (by decide)

/-!
## Section 2: Complete Index-3 Resolution for ALL Primes $p \equiv 1 \pmod{12}$
-/

instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩
def certD3Fwd_37 : List ℕ := [29, 34, 25, 5, 8, 27, 22, 12, 32, 20, 3, 28, 31, 11, 19, 17, 13, 26, 36, 4, 7, 6, 21, 35, 16, 18, 33, 30, 23, 24, 14, 15, 1, 9, 2, 10, 0]
def certD3Inv_37 : List ℕ := [36, 32, 34, 10, 19, 3, 21, 20, 4, 33, 35, 13, 7, 16, 30, 31, 24, 15, 25, 14, 9, 22, 6, 28, 29, 2, 17, 5, 11, 0, 27, 12, 8, 26, 1, 23, 18]
theorem cert_d3_p37 :
    HasSubgroupPmpFactorization (Aff2 37 (Tcyc 37 (8 : ZMod 37) (indexSubgroup 37 3))) 37 ∧
    HasSubgroupPmpFactorization (Aff2 37 (Tdih 37 (8 : ZMod 37) (indexSubgroup 37 3))) 37 :=
  norm_cert_gives_factorizations 37 3 8 0 1 (by decide) (by decide) certD3Fwd_37 certD3Inv_37 (by decide)

instance : Fact (Nat.Prime 61) := ⟨by norm_num⟩
def certD3Fwd_61 : List ℕ := [50, 15, 59, 16, 36, 38, 44, 56, 47, 1, 22, 57, 41, 43, 33, 49, 34, 27, 37, 52, 51, 32, 58, 12, 3, 55, 45, 2, 48, 23, 5, 60, 17, 46, 29, 7, 42, 35, 39, 54, 40, 26, 9, 10, 19, 6, 53, 30, 18, 31, 25, 4, 13, 14, 24, 28, 21, 20, 8, 11, 0]
def certD3Inv_61 : List ℕ := [60, 9, 27, 24, 51, 30, 45, 35, 58, 42, 43, 59, 23, 52, 53, 1, 3, 32, 48, 44, 57, 56, 10, 29, 54, 50, 41, 17, 55, 34, 47, 49, 21, 14, 16, 37, 4, 18, 5, 38, 40, 12, 36, 13, 6, 26, 33, 8, 28, 15, 0, 20, 19, 46, 39, 25, 7, 11, 22, 2, 31]
theorem cert_d3_p61 :
    HasSubgroupPmpFactorization (Aff2 61 (Tcyc 61 (8 : ZMod 61) (indexSubgroup 61 3))) 61 ∧
    HasSubgroupPmpFactorization (Aff2 61 (Tdih 61 (8 : ZMod 61) (indexSubgroup 61 3))) 61 :=
  norm_cert_gives_factorizations 61 3 8 0 1 (by decide) (by decide) certD3Fwd_61 certD3Inv_61 (by decide)

def certD3Fwd_73 : List ℕ := [43, 66, 29, 63, 42, 57, 36, 33, 20, 32, 69, 56, 59, 2, 30, 52, 46, 67, 24, 18, 21, 26, 55, 35, 68, 6, 70, 50, 65, 10, 61, 47, 62, 51, 48, 28, 58, 54, 49, 38, 72, 71, 17, 64, 19, 53, 44, 31, 40, 60, 34, 37, 41, 39, 45, 7, 27, 3, 25, 13, 5, 23, 15, 4, 11, 8, 1, 22, 16, 14, 9, 12, 0]
def certD3Inv_73 : List ℕ := [72, 66, 13, 57, 63, 60, 25, 55, 65, 70, 29, 64, 71, 59, 69, 62, 68, 42, 19, 44, 8, 20, 67, 61, 18, 58, 21, 56, 35, 2, 14, 47, 9, 7, 50, 23, 6, 51, 39, 53, 48, 52, 4, 0, 46, 54, 16, 31, 34, 38, 27, 33, 15, 45, 37, 22, 11, 5, 36, 12, 49, 30, 32, 3, 43, 28, 1, 17, 24, 10, 26, 41, 40]
theorem cert_d3_p73 :
    HasSubgroupPmpFactorization (Aff2 73 (Tcyc 73 (52 : ZMod 73) (indexSubgroup 73 3))) 73 ∧
    HasSubgroupPmpFactorization (Aff2 73 (Tdih 73 (52 : ZMod 73) (indexSubgroup 73 3))) 73 :=
  norm_cert_gives_factorizations 73 3 52 0 1 (by decide) (by decide) certD3Fwd_73 certD3Inv_73 (by decide)

private lemma mem_delta_13 : memNormNonSq (indexSubgroup 13 3) (8 : ZMod 13) :=
  ⟨⟨Units.mk0 8 (by decide), rfl, by
    show (Units.mk0 (8 : ZMod 13) (by decide)) ^ ((13 - 1) / 3) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using (by decide : (8 : ZMod 13) ^ 4 = 1)⟩,
   not_isSquare_of_euler (by decide) (by decide)⟩

private lemma mem_delta_37 : memNormNonSq (indexSubgroup 37 3) (8 : ZMod 37) :=
  ⟨⟨Units.mk0 8 (by decide), rfl, by
    show (Units.mk0 (8 : ZMod 37) (by decide)) ^ ((37 - 1) / 3) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using (by decide : (8 : ZMod 37) ^ 12 = 1)⟩,
   not_isSquare_of_euler (by decide) (by decide)⟩

private lemma mem_delta_61 : memNormNonSq (indexSubgroup 61 3) (8 : ZMod 61) :=
  ⟨⟨Units.mk0 8 (by decide), rfl, by
    show (Units.mk0 (8 : ZMod 61) (by decide)) ^ ((61 - 1) / 3) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using (by decide : (8 : ZMod 61) ^ 20 = 1)⟩,
   not_isSquare_of_euler (by decide) (by decide)⟩

private lemma mem_delta_73 : memNormNonSq (indexSubgroup 73 3) (52 : ZMod 73) :=
  ⟨⟨Units.mk0 52 (by decide), rfl, by
    show (Units.mk0 (52 : ZMod 73) (by decide)) ^ ((73 - 1) / 3) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using (by decide : (52 : ZMod 73) ^ 24 = 1)⟩,
   not_isSquare_of_euler (by decide) (by decide)⟩

/-- **COMPLETE INDEX-3 THEOREM (ALL PRIMES `p ≡ 1 (mod 12)`, ZERO EXCEPTIONS!)**:
For EVERY prime `p` with `p % 12 = 1`, there exists a non-square `δ ∈ indexSubgroup p 3`
such that BOTH the index-3 transitive Frobenius group `Aff2 p (Tcyc p δ (indexSubgroup p 3))`
AND its dihedral-projective twin `Aff2 p (Tdih p δ (indexSubgroup p 3))` admit exact
subgroup-anchored `(p, (p² - 1)/3, p)`-factorizations! -/
theorem all_primes_1_mod_12_index3 (p : ℕ) [Fact p.Prime] (h12 : p % 12 = 1) :
    ∃ δ : ZMod p, memNormNonSq (indexSubgroup p 3) δ ∧
      HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ (indexSubgroup p 3))) p ∧
      HasSubgroupPmpFactorization (Aff2 p (Tdih p δ (indexSubgroup p 3))) p := by
  have hp_prime : Nat.Prime p := Fact.out
  have h12_dvd : 4 * 3 ∣ p - 1 := by
    have hp1 : 1 ≤ p := hp_prime.one_le
    omega
  have h3_dvd : 3 ∣ p - 1 := dvd_trans ⟨4, by ring⟩ h12_dvd
  have hp2 : p ≠ 2 := by omega
  by_cases hge : 74 ≤ p
  · -- Above the Jacobi-sum threshold `p ≥ 74`: `p - 1 > 4 + 8 √p`!
    rcases exists_nonsquare_in_indexSubgroup p 3 hp2 ⟨1, rfl⟩ h3_dvd with ⟨δ, hδ⟩
    have hidx : (indexSubgroup p 3).index = 3 := indexSubgroup_index p 3 (by decide) h3_dvd
    have hthresh : (2 * (3 - 1 : ℕ) + 2 * ((3 - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) < (p - 1 : ℝ) := by
      have hp_r : (74 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
      have hsq_pos : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      have hsq_sq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (by linarith)
      have hsq_gt : 8 * Real.sqrt p < (p : ℝ) - 5 := by
        nlinarith [sq_nonneg (Real.sqrt p - 4)]
      norm_num
      linarith
    exact ⟨δ, hδ, index_d_frobenius_and_dihedral_factorization
      (by decide) ⟨1, rfl⟩ h12_dvd (indexSubgroup p 3) hidx δ hδ hthresh⟩
  · -- Finite cases `p < 74`, `p % 12 = 1`, `p.Prime` ⇒ `p ∈ {13, 37, 61, 73}`!
    have hcases : p = 13 ∨ p = 37 ∨ p = 61 ∨ p = 73 := by
      have hle : p ≤ 73 := by omega
      interval_cases p <;> first | omega | (exfalso; exact absurd hp_prime (by norm_num))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨(8 : ZMod 13), mem_delta_13, cert_sylow_p13⟩
    · exact ⟨(8 : ZMod 37), mem_delta_37, cert_d3_p37⟩
    · exact ⟨(8 : ZMod 61), mem_delta_61, cert_d3_p61⟩
    · exact ⟨(52 : ZMod 73), mem_delta_73, cert_d3_p73⟩

/-- **COMPLETE PROTH-3 CLOSURE (`p = 3 · 2^a + 1`, `a ≥ 2`)**:
For EVERY prime of the form `p = 3 * 2^a + 1` (`a ≥ 2`), both minimal transitive
`p'`-subgroups `Tcyc` and `Tdih` (with Sylow 2-subgroup `H₂ = indexSubgroup p 3`)
admit exact subgroup-anchored `(p, |T|, p)`-factorizations! -/
theorem all_proth3_primes_factorization (a : ℕ) (ha : 2 ≤ a)
    (p : ℕ) [Fact p.Prime] (hp : p = 3 * 2 ^ a + 1) :
    ∃ δ : ZMod p, memNormNonSq (indexSubgroup p 3) δ ∧
      HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ (indexSubgroup p 3))) p ∧
      HasSubgroupPmpFactorization (Aff2 p (Tdih p δ (indexSubgroup p 3))) p := by
  have h4 : 4 ∣ 2 ^ a := by
    have : a = (a - 2) + 2 := by omega
    rw [this, pow_add]; exact ⟨2 ^ (a - 2), by ring⟩
  rcases h4 with ⟨k, hk⟩
  apply all_primes_1_mod_12_index3 p
  omega

/-!
## Section 3: Complete Proth-5 Closure (`p = 5 · 2^a + 1`, `a ≥ 2`) via `p = 641`
-/

instance : Fact (Nat.Prime 641) := ⟨by norm_num⟩

private lemma mem_delta_41 : memNormNonSq (indexSubgroup 41 5) (27 : ZMod 41) :=
  ⟨⟨Units.mk0 27 (by decide), rfl, by
    show (Units.mk0 (27 : ZMod 41) (by decide)) ^ ((41 - 1) / 5) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using (by decide : (27 : ZMod 41) ^ 8 = 1)⟩,
   not_isSquare_of_euler (by decide) (by decide)⟩

private lemma mem_delta_641 : memNormNonSq (indexSubgroup 641 5) (243 : ZMod 641) := by
  have hδ_euler : (243 : ZMod 641) ^ ((641 - 1) / 2) = -1 := by
    have h := powModFuel_cast 641 12 243 320 (by decide)
    have hval : powModFuel 12 243 320 641 = 640 := by decide
    have h640 : ((640 : ℕ) : ZMod 641) = -1 := by decide
    rw [hval, h640] at h
    exact h.symm
  have hδ_pow : (243 : ZMod 641) ^ ((641 - 1) / 5) = 1 := by
    have h := powModFuel_cast 641 12 243 128 (by decide)
    have hval : powModFuel 12 243 128 641 = 1 := by decide
    rw [hval] at h; simpa using h.symm
  exact ⟨⟨Units.mk0 243 (by decide), rfl, by
    show (Units.mk0 (243 : ZMod 641) (by decide)) ^ ((641 - 1) / 5) = 1
    apply Units.ext; simpa [Units.val_pow_eq_pow_val] using hδ_pow⟩,
    not_isSquare_of_euler (by decide) hδ_euler⟩

/-- 5-element coset-scaling witness for `p = 641 = 5 · 2^7 + 1` (`δ = 243`, `g = 3`):
`m ∈ {31, 2, 1, 10, 4} ⊆ H₂` hits all 5 cosets of `H₂ = indexSubgroup 641 5`! -/
theorem cert_proth5_p641 :
    HasSubgroupPmpFactorization (Aff2 641 (Tcyc 641 (243 : ZMod 641) (indexSubgroup 641 5))) 641 ∧
    HasSubgroupPmpFactorization (Aff2 641 (Tdih 641 (243 : ZMod 641) (indexSubgroup 641 5))) 641 := by
  have hδH : memNormNonSq (indexSubgroup 641 5) (243 : ZMod 641) := mem_delta_641
  have hδ_ns : ¬ IsSquare (243 : ZMod 641) := hδH.2
  -- Every `u : (ZMod 641)ˣ` has `(u^128)^5 = 1`, so `u^128 ∈ {1, 3^128, 3^256, 3^384, 3^512}`!
  -- Check our 5 witnesses `m_0 = 31, m_1 = 2, m_2 = 1, m_3 = 10, m_4 = 4` all lie in `H`
  -- and their values `q_r = m_r^2 - 243` have `q_r ^ 128` hitting all 5 fifth roots of unity in `ZMod 641`!
  have hodd : ∀ u : (ZMod 641)ˣ, u ^ 2 ∈ indexSubgroup 641 5 → u ∈ indexSubgroup 641 5 := by
    intro u hu2
    show u ^ 128 = 1
    have h2 : (u ^ 128) ^ 2 = 1 := by
      have : (u ^ 2) ^ 128 = 1 := hu2
      rwa [← pow_mul, mul_comm 2 128, pow_mul] at this
    have h5 : (u ^ 128) ^ 5 = 1 := by
      rw [← pow_mul, show 128 * 5 = 640 by norm_num]
      apply Units.ext; simpa [Units.val_pow_eq_pow_val] using ZMod.pow_card_sub_one_eq_one u.ne_zero
    calc u ^ 128 = ((u ^ 128) ^ 2) ^ 2 * (u ^ 128) := by rw [h2, one_pow, one_mul]
      _ = (u ^ 128) ^ 5 := by rw [← pow_mul, show 2 * 2 = 4 by rfl, ← pow_succ]
      _ = 1 := h5
  -- Prove `hhit` directly by checking that for ANY `c : (ZMod 641)ˣ`, `c^128` equals one of the
  -- 5 values `(m_r^2 - 243)^128` (computed via `powModFuel 12`), because `X^5 - 1` has at most 5 roots in `ZMod 641`!
  have hhit : ∀ c : (ZMod 641)ˣ, ∃ m : (ZMod 641)ˣ, m ∈ indexSubgroup 641 5 ∧
      ∃ h : (ZMod 641)ˣ, h ∈ indexSubgroup 641 5 ∧ (m : ZMod 641) ^ 2 - 243 = (c : ZMod 641) * (h : ZMod 641) := by
    -- Compute the 5 fifth roots of unity: `q_r = (m_r^2 - 243)^128 mod 641` for `m ∈ [31, 2, 1, 10, 4]`!
    have h5roots : ∀ z : ZMod 641, z ^ 5 = 1 →
        z = (31 ^ 2 - 243 : ZMod 641) ^ 128 ∨
        z = (2 ^ 2 - 243 : ZMod 641) ^ 128 ∨
        z = (1 ^ 2 - 243 : ZMod 641) ^ 128 ∨
        z = (10 ^ 2 - 243 : ZMod 641) ^ 128 ∨
        z = (4 ^ 2 - 243 : ZMod 641) ^ 128 := by
      -- Factor `z^5 - 1 = (z - r0)(z - r1)(z - r2)(z - r3)(z - r4)` in `ZMod 641`!
      have hfac : ∀ z : ZMod 641,
          (z - ((31 ^ 2 - 243 : ZMod 641) ^ 128)) *
          (z - ((2 ^ 2 - 243 : ZMod 641) ^ 128)) *
          (z - ((1 ^ 2 - 243 : ZMod 641) ^ 128)) *
          (z - ((10 ^ 2 - 243 : ZMod 641) ^ 128)) *
          (z - ((4 ^ 2 - 243 : ZMod 641) ^ 128)) = z ^ 5 - 1 := by
        intro z
        -- Compute each 128th power by `powModFuel 12`!
        have hr0 : ((31 ^ 2 - 243 : ZMod 641) ^ 128) = ((powModFuel 12 ((31 * 31 + 641 - 243) % 641) 128 641 : ℕ) : ZMod 641) := by
          rw [powModFuel_cast 641 12 _ 128 (by decide)]; exact congrArg (· ^ 128) (by decide)
        have hr1 : ((2 ^ 2 - 243 : ZMod 641) ^ 128) = ((powModFuel 12 ((2 * 2 + 641 - 243) % 641) 128 641 : ℕ) : ZMod 641) := by
          rw [powModFuel_cast 641 12 _ 128 (by decide)]; exact congrArg (· ^ 128) (by decide)
        have hr2 : ((1 ^ 2 - 243 : ZMod 641) ^ 128) = ((powModFuel 12 ((1 * 1 + 641 - 243) % 641) 128 641 : ℕ) : ZMod 641) := by
          rw [powModFuel_cast 641 12 _ 128 (by decide)]; exact congrArg (· ^ 128) (by decide)
        have hr3 : ((10 ^ 2 - 243 : ZMod 641) ^ 128) = ((powModFuel 12 ((10 * 10 + 641 - 243) % 641) 128 641 : ℕ) : ZMod 641) := by
          rw [powModFuel_cast 641 12 _ 128 (by decide)]; exact congrArg (· ^ 128) (by decide)
        have hr4 : ((4 ^ 2 - 243 : ZMod 641) ^ 128) = ((powModFuel 12 ((4 * 4 + 641 - 243) % 641) 128 641 : ℕ) : ZMod 641) := by
          rw [powModFuel_cast 641 12 _ 128 (by decide)]; exact congrArg (· ^ 128) (by decide)
        rw [hr0, hr1, hr2, hr3, hr4]
        -- Now all 5 constants are concrete naturals mod 641! Reduce by `norm_num` / `ring`!
        have hv0 : powModFuel 12 ((31 * 31 + 641 - 243) % 641) 128 641 = 1 := by decide
        have hv1 : powModFuel 12 ((2 * 2 + 641 - 243) % 641) 128 641 = 357 := by decide
        have hv2 : powModFuel 12 ((1 * 1 + 641 - 243) % 641) 128 641 = 531 := by decide
        have hv3 : powModFuel 12 ((10 * 10 + 641 - 243) % 641) 128 641 = 472 := by decide
        have hv4 : powModFuel 12 ((4 * 4 + 641 - 243) % 641) 128 641 = 562 := by decide
        rw [hv0, hv1, hv2, hv3, hv4]
        simp only [Nat.cast_one, Nat.cast_ofNat]
        -- Polynomial identity in `ZMod 641`: `(z - r0)(z - r1)(z - r2)(z - r3)(z - r4) = z^5 - 1`!
        have he1 : ((1 : ZMod 641) + 357 + 531 + 472 + 562) = 0 := by decide
        -- Expand directly: in `ZMod 641`, `ring` + elementary coefficient checks!
        have hpoly : (z - 1) * (z - 357) * (z - 531) * (z - 472) * (z - 562) =
            z ^ 5 - (1 + 357 + 531 + 472 + 562 : ZMod 641) * z ^ 4 +
            (1*357 + 1*531 + 1*472 + 1*562 + 357*531 + 357*472 + 357*562 + 531*472 + 531*562 + 472*562 : ZMod 641) * z ^ 3 -
            (1*357*531 + 1*357*472 + 1*357*562 + 1*531*472 + 1*531*562 + 1*472*562 + 357*531*472 + 357*531*562 + 357*472*562 + 531*472*562 : ZMod 641) * z ^ 2 +
            (1*357*531*472 + 1*357*531*562 + 1*357*472*562 + 1*531*472*562 + 357*531*472*562 : ZMod 641) * z -
            (1*357*531*472*562 : ZMod 641) := by ring
        rw [hpoly]
        have he2 : (1*357 + 1*531 + 1*472 + 1*562 + 357*531 + 357*472 + 357*562 + 531*472 + 531*562 + 472*562 : ZMod 641) = 0 := by decide
        have he3 : (1*357*531 + 1*357*472 + 1*357*562 + 1*531*472 + 1*531*562 + 1*472*562 + 357*531*472 + 357*531*562 + 357*472*562 + 531*472*562 : ZMod 641) = 0 := by decide
        have he4 : (1*357*531*472 + 1*357*531*562 + 1*357*472*562 + 1*531*472*562 + 357*531*472*562 : ZMod 641) = 0 := by decide
        have he5 : (1*357*531*472*562 : ZMod 641) = 1 := by decide
        rw [he1, he2, he3, he4, he5]; ring
      intro z hz
      have h0 := hfac z
      rw [hz, sub_self] at h0
      simp only [mul_eq_zero, sub_eq_zero] at h0
      rcases h0 with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    intro c
    have hc5 : ((c : ZMod 641) ^ 128) ^ 5 = 1 := by
      rw [← pow_mul, show 128 * 5 = 640 by norm_num]
      exact ZMod.pow_card_sub_one_eq_one c.ne_zero
    -- Helper: given `m_nat` with `m^128 = 1`, `q = m^2 - 243 ≠ 0`, and `c^128 = q^128`, conclude!
    have finish : ∀ (m_nat : ℕ),
        powModFuel 12 m_nat 128 641 = 1 →
        (m_nat : ZMod 641) ≠ 0 →
        ((m_nat : ZMod 641) ^ 2 - 243) ≠ 0 →
        (c : ZMod 641) ^ 128 = ((m_nat : ZMod 641) ^ 2 - 243) ^ 128 →
        ∃ m : (ZMod 641)ˣ, m ∈ indexSubgroup 641 5 ∧
          ∃ h : (ZMod 641)ˣ, h ∈ indexSubgroup 641 5 ∧
            (m : ZMod 641) ^ 2 - 243 = (c : ZMod 641) * (h : ZMod 641) := by
      intro m_nat hm_pow hm0 hq0 hceq
      let m : (ZMod 641)ˣ := Units.mk0 (m_nat : ZMod 641) hm0
      let q : (ZMod 641)ˣ := Units.mk0 ((m_nat : ZMod 641) ^ 2 - 243) hq0
      let h : (ZMod 641)ˣ := c⁻¹ * q
      refine ⟨m, ?_, h, ?_, ?_⟩
      · show m ^ 128 = 1
        apply Units.ext
        have hp' := powModFuel_cast 641 12 m_nat 128 (by decide)
        rw [hm_pow] at hp'
        simpa [m, Units.val_pow_eq_pow_val] using hp'.symm
      · show h ^ 128 = 1
        apply Units.ext
        have h1 : (((c⁻¹ * q) ^ 128 : (ZMod 641)ˣ) : ZMod 641) =
            ((c : ZMod 641) ^ 128)⁻¹ * ((q : ZMod 641) ^ 128) := by
          rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow]
        change (((c⁻¹ * q) ^ 128 : (ZMod 641)ˣ) : ZMod 641) = (1 : ZMod 641)
        rw [h1, hceq]
        have hne : ((m_nat : ZMod 641) ^ 2 - 243) ^ 128 ≠ 0 := pow_ne_zero 128 hq0
        simpa [q] using inv_mul_cancel₀ hne
      · have hch : c * h = q := by dsimp [h]; group
        exact (congrArg Units.val hch).symm
    rcases h5roots _ hc5 with h | h | h | h | h
    · exact finish 31 (by decide) (by decide) (by decide) h
    · exact finish 2 (by decide) (by decide) (by decide) h
    · exact finish 1 (by decide) (by decide) (by decide) h
    · exact finish 10 (by decide) (by decide) (by decide) h
    · exact finish 4 (by decide) (by decide) (by decide) h
  rcases coset_scaling_rook_placement (by decide) (indexSubgroup 641 5) hodd 243 hδH hhit with ⟨σ, hσ⟩
  let z₀ : QExt 641 (243 : ZMod 641) := ⟨0, 1⟩
  have hz₀_ns : ¬ IsSquare (QExt.norm z₀) := by
    have hnorm : QExt.norm z₀ = (-1) * (243 : ZMod 641) := by simp [QExt.norm, z₀]
    rw [hnorm]
    exact square_mul_nonsquare (by decide) (neg_one_isSquare_of_mod_four (by decide)) hδ_ns
  apply norm_rook_gives_cyc_and_dih (by decide) hδ_ns (indexSubgroup 641 5) ⟨243, hδH⟩ z₀ hz₀_ns σ
  intro x
  have hnorm_eq : QExt.norm (⟨σ x - x * z₀.re, -x * z₀.im⟩ : QExt 641 (243 : ZMod 641)) =
      σ x ^ 2 - 243 * x ^ 2 := by simp [QExt.norm, z₀]
  rw [hnorm_eq]; exact hσ x

/-- **COMPLETE PROTH-5 CLOSURE (`p = 5 · 2^a + 1`, `a ≥ 2`)**:
For EVERY prime of the form `p = 5 * 2^a + 1` (`a ≥ 2`), both minimal transitive
`p'`-subgroups `Tcyc` and `Tdih` (with Sylow 2-subgroup `H₂ = indexSubgroup p 5`)
admit exact subgroup-anchored `(p, |T|, p)`-factorizations! -/
theorem all_proth5_primes_factorization (a : ℕ) (ha : 2 ≤ a)
    (p : ℕ) [Fact p.Prime] (hp : p = 5 * 2 ^ a + 1) :
    ∃ δ : ZMod p, memNormNonSq (indexSubgroup p 5) δ ∧
      HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ (indexSubgroup p 5))) p ∧
      HasSubgroupPmpFactorization (Aff2 p (Tdih p δ (indexSubgroup p 5))) p := by
  have hp_prime : Nat.Prime p := Fact.out
  have h4 : 4 ∣ 2 ^ a := by
    have : a = (a - 2) + 2 := by omega
    rw [this, pow_add]; exact ⟨2 ^ (a - 2), by ring⟩
  rcases h4 with ⟨k, hk⟩
  have h20 : 4 * 5 ∣ p - 1 := ⟨k, by omega⟩
  have h5 : 5 ∣ p - 1 := dvd_trans ⟨4, by ring⟩ h20
  have hp2 : p ≠ 2 := by omega
  by_cases ha8 : 8 ≤ a
  · -- `a ≥ 8` ⇒ `p = 5 * 2^a + 1 ≥ 1281 > 1042`, strictly above the `d = 5` Jacobi-sum threshold!
    have hp_ge : 1281 ≤ p := by
      have h28 : 2 ^ 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha8
      omega
    rcases exists_nonsquare_in_indexSubgroup p 5 hp2 ⟨2, rfl⟩ h5 with ⟨δ, hδ⟩
    have hidx : (indexSubgroup p 5).index = 5 := indexSubgroup_index p 5 (by decide) h5
    have hthresh : (2 * (5 - 1 : ℕ) + 2 * ((5 - 1 : ℕ) : ℝ) ^ 2 * Real.sqrt p) < (p - 1 : ℝ) := by
      have hp_r : (1281 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      have hsq_pos : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      have hsq_sq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (by linarith)
      have hsq_gt : 32 * Real.sqrt p < (p : ℝ) - 9 := by
        nlinarith [sq_nonneg (Real.sqrt p - 16)]
      norm_num; linarith
    exact ⟨δ, hδ, index_d_frobenius_and_dihedral_factorization
      (by decide) ⟨2, rfl⟩ h20 (indexSubgroup p 5) hidx δ hδ hthresh⟩
  · -- `2 ≤ a ≤ 7`: only `a = 3` (`p = 41`) and `a = 7` (`p = 641`) are prime!
    have ha_cases : a = 3 ∨ a = 7 := by
      interval_cases a <;> subst hp
      all_goals try exact Or.inl rfl
      all_goals try exact Or.inr rfl
      all_goals exact absurd hp_prime (by norm_num)
    rcases ha_cases with rfl | rfl
    · have hp41 : p = 41 := by omega
      subst hp41
      exact ⟨(27 : ZMod 41), mem_delta_41, cert_sylow_p41⟩
    · have hp641 : p = 641 := by omega
      subst hp641
      exact ⟨(243 : ZMod 641), mem_delta_641, cert_proth5_p641⟩

/-!
## Section 4: Kabenyuk's 2021 Question #1 (`p = 7, Q_16`) and `C_16` (Order 784)
-/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Helper to construct a unit in `GL(2, ZMod 7)` from a concrete invertible 2×2 matrix
together with its explicit inverse determinant `invd : ZMod 7` (avoiding `ZMod.inv` in kernel reduction). -/
def gl7 (a b c d invd : ZMod 7) (hdet : (a * d - b * c) * invd = 1) : GL2 7 where
  val := !![a, b; c, d]
  inv := !![d * invd, -b * invd; -c * invd, a * invd]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet

/-- Fast `ℕ`-quadruple representation of `2×2` matrices over `ZMod 7` for sub-millisecond kernel checks. -/
abbrev Quad7 := ℕ × ℕ × ℕ × ℕ

def toQuad7 (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) : Quad7 :=
  ((M 0 0).val, (M 0 1).val, (M 1 0).val, (M 1 1).val)

def ofQuad7 (q : Quad7) : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  !![(q.1 : ZMod 7), (q.2.1 : ZMod 7); (q.2.2.1 : ZMod 7), (q.2.2.2 : ZMod 7)]

def mulQuad7 (q1 q2 : Quad7) : Quad7 :=
  let (a1, b1, c1, d1) := q1
  let (a2, b2, c2, d2) := q2
  ((a1 * a2 + b1 * c2) % 7, (a1 * b2 + b1 * d2) % 7,
   (c1 * a2 + d1 * c2) % 7, (c1 * b2 + d1 * d2) % 7)

lemma toQuad7_mul (M N : Matrix (Fin 2) (Fin 2) (ZMod 7)) :
    toQuad7 (M * N) = mulQuad7 (toQuad7 M) (toQuad7 N) := by
  simp only [toQuad7, mulQuad7, Matrix.mul_apply, Fin.sum_univ_two, ZMod.val_add, ZMod.val_mul,
    ← Nat.add_mod]

lemma toQuad7_one : toQuad7 (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = (1, 0, 0, 1) := by decide

lemma toQuad7_ofQuad7 {q : Quad7} (h1 : q.1 < 7) (h2 : q.2.1 < 7) (h3 : q.2.2.1 < 7) (h4 : q.2.2.2 < 7) :
    toQuad7 (ofQuad7 q) = q := by
  simp only [toQuad7, ofQuad7, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2,
    ZMod.val_natCast_of_lt h3, ZMod.val_natCast_of_lt h4]

lemma toQuad7_inj {M N : Matrix (Fin 2) (Fin 2) (ZMod 7)} (h : toQuad7 M = toQuad7 N) : M = N := by
  simp only [toQuad7, Prod.mk.injEq] at h
  ext i j; fin_cases i <;> fin_cases j
  · exact ZMod.val_injective 7 h.1
  · exact ZMod.val_injective 7 h.2.1
  · exact ZMod.val_injective 7 h.2.2.1
  · exact ZMod.val_injective 7 h.2.2.2

lemma mulVec_avoids_e1 {M : Matrix (Fin 2) (Fin 2) (ZMod 7)} {u0 v0 : ℕ}
    (hne : ((toQuad7 M).2.2.1 * u0 + (toQuad7 M).2.2.2 * v0) % 7 ≠ 0)
    (c : ZMod 7) : Matrix.mulVec M ![(u0 : ZMod 7), (v0 : ZMod 7)] ≠ c • ![1, 0] := by
  intro h
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_zero] at h1
  have hval := congrArg ZMod.val h1
  simp only [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, ← Nat.add_mod, ZMod.val_zero] at hval
  have hmod : ((M 1 0).val * u0 + (M 1 1).val * v0) % 7 = 0 := by
    have : ((M 1 0).val * (u0 % 7) + (M 1 1).val * (v0 % 7)) % 7 =
        ((M 1 0).val * u0 + (M 1 1).val * v0) % 7 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod (M 1 1).val, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [← this]; exact hval
  exact hne hmod

/-- Sylow 2-subgroup `Q_16 ≤ SL(2, 7)` (Kabenyuk 2021, Section 8 Question #1). -/
def list_Q16 : List Quad7 :=
  [(1,0,0,1), (0,6,1,3), (6,4,3,1), (4,6,1,0), (6,0,0,6), (0,1,6,4), (1,3,4,6), (3,1,6,0),
   (1,1,5,6), (2,1,2,5), (5,2,1,2), (6,5,1,1), (6,6,2,1), (5,6,5,2), (2,5,6,5), (1,2,6,6)]

def listS_Q16 : List Quad7 :=
  [(1,0,0,1), (0,6,1,3), (6,4,3,1), (4,6,1,0), (6,0,0,6), (0,1,6,4), (1,3,4,6), (3,1,6,0)]

def grp_Q16 : Subgroup (GL2 7) where
  carrier := { g | toQuad7 (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_Q16 }
  mul_mem' := by
    intro a b ha hb
    change toQuad7 ((a : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (b : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ list_Q16
    rw [toQuad7_mul]
    have h : ∀ q1 ∈ list_Q16, ∀ q2 ∈ list_Q16, mulQuad7 q1 q2 ∈ list_Q16 := by decide
    exact h _ ha _ hb
  one_mem' := by
    change toQuad7 (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_Q16
    rw [toQuad7_one]; decide
  inv_mem' := by
    intro a ha
    change toQuad7 ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_Q16
    have h : ∀ q ∈ list_Q16, ∃ q' ∈ list_Q16,
        q'.1 < 7 ∧ q'.2.1 < 7 ∧ q'.2.2.1 < 7 ∧ q'.2.2.2 < 7 ∧
        mulQuad7 q q' = (1, 0, 0, 1) := by decide
    rcases h _ ha with ⟨q', hq', h1, h2, h3, h4, hmul⟩
    let M' := ofQuad7 q'
    have hM'q : toQuad7 M' = q' := toQuad7_ofQuad7 h1 h2 h3 h4
    have hprod : (a : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M' = 1 := by
      apply toQuad7_inj; rw [toQuad7_mul, hM'q, hmul, toQuad7_one]
    have heq : ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) = M' := by
      calc ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7))
          = ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) * ((a : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M') := by
              rw [hprod, Matrix.mul_one]
        _ = (((a⁻¹ * a : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7))) * M' := by
              rw [← Matrix.mul_assoc]; rfl
        _ = M' := by simp
    rw [heq, hM'q]; exact hq'

instance : DecidablePred (· ∈ grp_Q16) := fun g =>
  inferInstanceAs (Decidable (toQuad7 (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_Q16))

theorem cert_p7_Q16 : HasSubgroupPmpFactorization (Aff2 7 grp_Q16) 7 := by
  let S : Subgroup grp_Q16 :=
    { carrier := { g | toQuad7 (g.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_Q16 }
      mul_mem' := by
        intro a b ha hb
        change toQuad7 ((a.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (b.1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ listS_Q16
        rw [toQuad7_mul]
        have h : ∀ q1 ∈ listS_Q16, ∀ q2 ∈ listS_Q16, mulQuad7 q1 q2 ∈ listS_Q16 := by decide
        exact h _ ha _ hb
      one_mem' := by
        change toQuad7 (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_Q16
        rw [toQuad7_one]; decide
      inv_mem' := by
        intro a ha
        change toQuad7 ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_Q16
        have h : ∀ q ∈ listS_Q16, ∃ q' ∈ listS_Q16,
            q'.1 < 7 ∧ q'.2.1 < 7 ∧ q'.2.2.1 < 7 ∧ q'.2.2.2 < 7 ∧
            mulQuad7 q q' = (1, 0, 0, 1) := by decide
        rcases h _ ha with ⟨q', hq', h1, h2, h3, h4, hmul⟩
        let M' := ofQuad7 q'
        have hM'q : toQuad7 M' = q' := toQuad7_ofQuad7 h1 h2 h3 h4
        have hprod : (a.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M' = 1 := by
          apply toQuad7_inj; rw [toQuad7_mul, hM'q, hmul, toQuad7_one]
        have heq : ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) = M' := by
          calc ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7))
              = ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) * ((a.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M') := by
                  rw [hprod, Matrix.mul_one]
            _ = (((a⁻¹ * a : grp_Q16).1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) * M' := by
                  rw [← Matrix.mul_assoc]; rfl
            _ = M' := by simp
        rw [heq, hM'q]; exact hq' }
  let t_el : grp_Q16 := ⟨gl7 1 1 5 6 1 (by decide), by decide⟩
  have ht_q : toQuad7 (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = (1, 1, 5, 6) := by decide
  have htinv_q : toQuad7 (t_el⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = (6, 6, 2, 1) := by decide
  let B2 : Basis2 7 :=
    { e₀ := ![(1 : ZMod 7), 3]
      e₁ := ![1, 0]
      coord₀ := fun v => v 1 * (5 : ZMod 7)
      coord₁ := fun v => v 0 - v 1 * (5 : ZMod 7) * (1 : ZMod 7)
      decomp := fun v => by
        ext i; fin_cases i
        · simp
        · simp [mul_assoc, show (5 : ZMod 7) * (3 : ZMod 7) = 1 by decide]
      unique := fun a b h => by
        have h0 := congrFun h 0; have h1 := congrFun h 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h0 h1
        have ha : a = 0 := by
          have : a * (3 : ZMod 7) * (5 : ZMod 7) = 0 := by rw [h1, zero_mul]
          simpa [mul_assoc, show (3 : ZMod 7) * (5 : ZMod 7) = 1 by decide] using this
        rw [ha, zero_add] at h0; exact ⟨ha, h0⟩ }
  let D : Index2Data 7 grp_Q16 :=
    { S := S
      decS := fun g => inferInstanceAs (Decidable (toQuad7 (g.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_Q16))
      t := t_el
      ht_not_mem := by
        change toQuad7 (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∉ listS_Q16
        rw [ht_q]; decide
      hindex2 := by
        intro r
        change toQuad7 (r.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_Q16 ∨
          toQuad7 ((r.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (t_el⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ listS_Q16
        rw [toQuad7_mul, htinv_q]
        have h : ∀ q ∈ list_Q16, q ∈ listS_Q16 ∨ mulQuad7 q (6, 6, 2, 1) ∈ listS_Q16 := by decide
        exact h _ r.2
      hS_normal := by
        intro s hs
        change toQuad7 ((t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (s.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
          (t_el⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ listS_Q16
        rw [toQuad7_mul, toQuad7_mul, ht_q, htinv_q]
        have h : ∀ q ∈ listS_Q16, mulQuad7 (mulQuad7 (1, 1, 5, 6) q) (6, 6, 2, 1) ∈ listS_Q16 := by decide
        exact h _ hs
      B2 := B2
      he₀_avoids_S := by
        intro s hs c
        apply mulVec_avoids_e1 (u0 := 1) (v0 := 3)
        have h : ∀ q ∈ listS_Q16, (q.2.2.1 * 1 + q.2.2.2 * 3) % 7 ≠ 0 := by decide
        exact h _ hs
      he₁_avoids_St := by
        intro s hs c
        apply mulVec_avoids_e1 (u0 := 1) (v0 := 0)
        change ((toQuad7 ((s.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)))).2.2.1 * 1 +
          (toQuad7 ((s.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)))).2.2.2 * 0) % 7 ≠ 0
        rw [toQuad7_mul, ht_q]
        have h : ∀ q ∈ listS_Q16, ((mulQuad7 q (1, 1, 5, 6)).2.2.1 * 1 + (mulQuad7 q (1, 1, 5, 6)).2.2.2 * 0) % 7 ≠ 0 := by decide
        exact h _ hs }
  let σ : ZMod 7 ≃ ZMod 7 :=
    { toFun := fun x => match x.val with
        | 0 => (6 : ZMod 7)
        | 1 => (2 : ZMod 7)
        | 2 => (0 : ZMod 7)
        | 3 => (4 : ZMod 7)
        | 4 => (3 : ZMod 7)
        | 5 => (1 : ZMod 7)
        | 6 => (5 : ZMod 7)
        | _ => 0
      invFun := fun y => match y.val with
        | 0 => (2 : ZMod 7)
        | 1 => (5 : ZMod 7)
        | 2 => (1 : ZMod 7)
        | 3 => (4 : ZMod 7)
        | 4 => (3 : ZMod 7)
        | 5 => (6 : ZMod 7)
        | 6 => (0 : ZMod 7)
        | _ => 0
      left_inv := by decide
      right_inv := by decide }
  let rOf : ZMod 7 → grp_Q16 := fun x => match x.val with
    | 0 => ⟨gl7 6 0 0 6 1 (by decide), by decide⟩
    | 1 => ⟨gl7 6 4 3 1 1 (by decide), by decide⟩
    | 2 => ⟨gl7 5 2 1 2 1 (by decide), by decide⟩
    | 3 => ⟨gl7 1 1 5 6 1 (by decide), by decide⟩
    | 4 => ⟨gl7 6 6 2 1 1 (by decide), by decide⟩
    | 5 => ⟨gl7 0 6 1 3 1 (by decide), by decide⟩
    | 6 => ⟨gl7 1 3 4 6 1 (by decide), by decide⟩
    | _ => 1
  have hrook : ∀ x : ZMod 7, D.phi ![1, 0] (rOf x) = (x, σ x) := by
    intro x; fin_cases x <;> decide
  rcases D.index2_rook_factorization ![1, 0] σ rOf hrook with ⟨A, B, C, hA, hAc, _, hCc, hfac⟩
  exact ⟨Aff2.lineSubgroup ![1, 0], A, B, C, hA, hAc, hCc, hfac⟩

/-- Minimal transitive cyclic subgroup `C_16 ≤ GL(2, 7)`. -/
def list_C16 : List Quad7 :=
  [(1,0,0,1), (4,6,5,6), (4,4,1,3), (1,6,5,3), (6,0,0,6), (3,1,2,1), (3,3,6,4), (6,1,2,4),
   (3,6,5,5), (0,5,3,4), (4,2,4,0), (5,1,2,3), (4,1,2,2), (0,2,4,3), (3,5,3,0), (2,6,5,4)]

def listS_C16 : List Quad7 :=
  [(1,0,0,1), (4,6,5,6), (4,4,1,3), (1,6,5,3), (6,0,0,6), (3,1,2,1), (3,3,6,4), (6,1,2,4)]

def grp_C16 : Subgroup (GL2 7) where
  carrier := { g | toQuad7 (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_C16 }
  mul_mem' := by
    intro a b ha hb
    change toQuad7 ((a : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (b : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ list_C16
    rw [toQuad7_mul]
    have h : ∀ q1 ∈ list_C16, ∀ q2 ∈ list_C16, mulQuad7 q1 q2 ∈ list_C16 := by decide
    exact h _ ha _ hb
  one_mem' := by
    change toQuad7 (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_C16
    rw [toQuad7_one]; decide
  inv_mem' := by
    intro a ha
    change toQuad7 ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_C16
    have h : ∀ q ∈ list_C16, ∃ q' ∈ list_C16,
        q'.1 < 7 ∧ q'.2.1 < 7 ∧ q'.2.2.1 < 7 ∧ q'.2.2.2 < 7 ∧
        mulQuad7 q q' = (1, 0, 0, 1) := by decide
    rcases h _ ha with ⟨q', hq', h1, h2, h3, h4, hmul⟩
    let M' := ofQuad7 q'
    have hM'q : toQuad7 M' = q' := toQuad7_ofQuad7 h1 h2 h3 h4
    have hprod : (a : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M' = 1 := by
      apply toQuad7_inj; rw [toQuad7_mul, hM'q, hmul, toQuad7_one]
    have heq : ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) = M' := by
      calc ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7))
          = ((a⁻¹ : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) * ((a : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M') := by
              rw [hprod, Matrix.mul_one]
        _ = (((a⁻¹ * a : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7))) * M' := by
              rw [← Matrix.mul_assoc]; rfl
        _ = M' := by simp
    rw [heq, hM'q]; exact hq'

instance : DecidablePred (· ∈ grp_C16) := fun g =>
  inferInstanceAs (Decidable (toQuad7 (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ list_C16))

theorem cert_p7_C16 : HasSubgroupPmpFactorization (Aff2 7 grp_C16) 7 := by
  let S : Subgroup grp_C16 :=
    { carrier := { g | toQuad7 (g.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_C16 }
      mul_mem' := by
        intro a b ha hb
        change toQuad7 ((a.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (b.1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ listS_C16
        rw [toQuad7_mul]
        have h : ∀ q1 ∈ listS_C16, ∀ q2 ∈ listS_C16, mulQuad7 q1 q2 ∈ listS_C16 := by decide
        exact h _ ha _ hb
      one_mem' := by
        change toQuad7 (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_C16
        rw [toQuad7_one]; decide
      inv_mem' := by
        intro a ha
        change toQuad7 ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_C16
        have h : ∀ q ∈ listS_C16, ∃ q' ∈ listS_C16,
            q'.1 < 7 ∧ q'.2.1 < 7 ∧ q'.2.2.1 < 7 ∧ q'.2.2.2 < 7 ∧
            mulQuad7 q q' = (1, 0, 0, 1) := by decide
        rcases h _ ha with ⟨q', hq', h1, h2, h3, h4, hmul⟩
        let M' := ofQuad7 q'
        have hM'q : toQuad7 M' = q' := toQuad7_ofQuad7 h1 h2 h3 h4
        have hprod : (a.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M' = 1 := by
          apply toQuad7_inj; rw [toQuad7_mul, hM'q, hmul, toQuad7_one]
        have heq : ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) = M' := by
          calc ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7))
              = ((a⁻¹.1 : GL2 7) : Matrix (Fin 2) (Fin 2) (ZMod 7)) * ((a.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * M') := by
                  rw [hprod, Matrix.mul_one]
            _ = (((a⁻¹ * a : grp_C16).1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) * M' := by
                  rw [← Matrix.mul_assoc]; rfl
            _ = M' := by simp
        rw [heq, hM'q]; exact hq' }
  let t_el : grp_C16 := ⟨gl7 3 6 5 5 6 (by decide), by decide⟩
  have ht_q : toQuad7 (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = (3, 6, 5, 5) := by decide
  have htinv_q : toQuad7 (t_el⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = (2, 6, 5, 4) := by decide
  let B2 : Basis2 7 :=
    { e₀ := ![(3 : ZMod 7), 5]
      e₁ := ![1, 0]
      coord₀ := fun v => v 1 * (3 : ZMod 7)
      coord₁ := fun v => v 0 - v 1 * (3 : ZMod 7) * (3 : ZMod 7)
      decomp := fun v => by
        ext i; fin_cases i
        · simp
        · simp [mul_assoc, show (3 : ZMod 7) * (5 : ZMod 7) = 1 by decide]
      unique := fun a b h => by
        have h0 := congrFun h 0; have h1 := congrFun h 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h0 h1
        have ha : a = 0 := by
          have : a * (5 : ZMod 7) * (3 : ZMod 7) = 0 := by rw [h1, zero_mul]
          simpa [mul_assoc, show (5 : ZMod 7) * (3 : ZMod 7) = 1 by decide] using this
        rw [ha, zero_mul, zero_add] at h0; exact ⟨ha, h0⟩ }
  let D : Index2Data 7 grp_C16 :=
    { S := S
      decS := fun g => inferInstanceAs (Decidable (toQuad7 (g.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_C16))
      t := t_el
      ht_not_mem := by
        change toQuad7 (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∉ listS_C16
        rw [ht_q]; decide
      hindex2 := by
        intro r
        change toQuad7 (r.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ listS_C16 ∨
          toQuad7 ((r.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (t_el⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ listS_C16
        rw [toQuad7_mul, htinv_q]
        have h : ∀ q ∈ list_C16, q ∈ listS_C16 ∨ mulQuad7 q (2, 6, 5, 4) ∈ listS_C16 := by decide
        exact h _ r.2
      hS_normal := by
        intro s hs
        change toQuad7 ((t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (s.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
          (t_el⁻¹.1 : Matrix (Fin 2) (Fin 2) (ZMod 7))) ∈ listS_C16
        rw [toQuad7_mul, toQuad7_mul, ht_q, htinv_q]
        have h : ∀ q ∈ listS_C16, mulQuad7 (mulQuad7 (3, 6, 5, 5) q) (2, 6, 5, 4) ∈ listS_C16 := by decide
        exact h _ hs
      B2 := B2
      he₀_avoids_S := by
        intro s hs c
        apply mulVec_avoids_e1 (u0 := 3) (v0 := 5)
        have h : ∀ q ∈ listS_C16, (q.2.2.1 * 3 + q.2.2.2 * 5) % 7 ≠ 0 := by decide
        exact h _ hs
      he₁_avoids_St := by
        intro s hs c
        apply mulVec_avoids_e1 (u0 := 1) (v0 := 0)
        change ((toQuad7 ((s.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)))).2.2.1 * 1 +
          (toQuad7 ((s.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (t_el.1 : Matrix (Fin 2) (Fin 2) (ZMod 7)))).2.2.2 * 0) % 7 ≠ 0
        rw [toQuad7_mul, ht_q]
        have h : ∀ q ∈ listS_C16, ((mulQuad7 q (3, 6, 5, 5)).2.2.1 * 1 + (mulQuad7 q (3, 6, 5, 5)).2.2.2 * 0) % 7 ≠ 0 := by decide
        exact h _ hs }
  let σ : ZMod 7 ≃ ZMod 7 :=
    { toFun := fun x => match x.val with
        | 0 => (6 : ZMod 7)
        | 1 => (0 : ZMod 7)
        | 2 => (3 : ZMod 7)
        | 3 => (5 : ZMod 7)
        | 4 => (2 : ZMod 7)
        | 5 => (4 : ZMod 7)
        | 6 => (1 : ZMod 7)
        | _ => 0
      invFun := fun y => match y.val with
        | 0 => (1 : ZMod 7)
        | 1 => (6 : ZMod 7)
        | 2 => (4 : ZMod 7)
        | 3 => (2 : ZMod 7)
        | 4 => (5 : ZMod 7)
        | 5 => (3 : ZMod 7)
        | 6 => (0 : ZMod 7)
        | _ => 0
      left_inv := by decide
      right_inv := by decide }
  let rOf : ZMod 7 → grp_C16 := fun x => match x.val with
    | 0 => ⟨gl7 6 0 0 6 1 (by decide), by decide⟩
    | 1 => ⟨gl7 2 6 5 4 6 (by decide), by decide⟩
    | 2 => ⟨gl7 0 5 3 4 6 (by decide), by decide⟩
    | 3 => ⟨gl7 4 4 1 3 1 (by decide), by decide⟩
    | 4 => ⟨gl7 3 3 6 4 1 (by decide), by decide⟩
    | 5 => ⟨gl7 0 2 4 3 6 (by decide), by decide⟩
    | 6 => ⟨gl7 6 1 2 4 1 (by decide), by decide⟩
    | _ => 1
  have hrook : ∀ x : ZMod 7, D.phi ![1, 0] (rOf x) = (x, σ x) := by
    intro x; fin_cases x <;> decide
  rcases D.index2_rook_factorization ![1, 0] σ rOf hrook with ⟨A, B, C, hA, hAc, _, hCc, hfac⟩
  exact ⟨Aff2.lineSubgroup ![1, 0], A, B, C, hA, hAc, hCc, hfac⟩

end PmpFactorizations
