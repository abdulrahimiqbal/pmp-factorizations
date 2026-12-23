import PmpFactorizations.RookPlacement
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Quadratic-Extension Norm Subgroups, Full Affine Frobenius Groups, and Shared Orbits

For any odd prime `p` and non-square `δ : ZMod p`, we construct the explicit
quadratic extension `QExt p δ ≃ F_{p²}` on `ZMod p × ZMod p` with `i² = δ`,
and for any subgroup `H_N ≤ (ZMod p)ˣ` containing a non-square we define:
* `Tcyc p δ H_N ≤ GL(2, ZMod p)` (cyclic-type norm subgroup of order `(p + 1) |H_N|`),
* `Tdih p δ H_N ≤ GL(2, ZMod p)` (dihedral-projective norm subgroup of order `(p + 1) |H_N|`).

We prove:
1. `norm_rook_gives_cyc_and_dih`: Any permutation `σ : ZMod p ≃ ZMod p` satisfying
   `norm(-x • e₀ + σ(x) • e₁) ∈ H_N` (where `norm(e₀)` is a non-square) simultaneously
   produces exact subgroup-anchored `(p, |T|, p)`-factorizations of BOTH
   `Aff2 p (Tcyc p δ H_N)` AND `Aff2 p (Tdih p δ H_N)`.
2. `full_affine_pmp_factorization` and `full_dihedral_pmp_factorization`:
   For **every** odd prime `p`, taking `H_N = ⊤` and the explicit derangement
   `σ(x) = x + 1` yields closed-form `(p, p² - 1, p)`-factorizations of
   `F_{p²} ⋊ F_{p²}ˣ` and its dihedral-projective twin.
-/

namespace PmpFactorizations

section QExt

variable (p : ℕ) [Fact p.Prime] (δ : ZMod p)

/-- Elements of the quadratic extension `F_p[√δ]` represented as pairs `(a, b)`. -/
@[ext]
structure QExt (p : ℕ) (δ : ZMod p) where
  re : ZMod p
  im : ZMod p
deriving DecidableEq

namespace QExt

variable {p δ}

def norm (z : QExt p δ) : ZMod p := z.re ^ 2 - δ * z.im ^ 2

def conj (z : QExt p δ) : QExt p δ := ⟨z.re, -z.im⟩

def qadd (z w : QExt p δ) : QExt p δ := ⟨z.re + w.re, z.im + w.im⟩
def qneg (z : QExt p δ) : QExt p δ := ⟨-z.re, -z.im⟩
def qmul (z w : QExt p δ) : QExt p δ :=
  ⟨z.re * w.re + δ * z.im * w.im, z.re * w.im + z.im * w.re⟩

def qone : QExt p δ := ⟨1, 0⟩
def qzero : QExt p δ := ⟨0, 0⟩

lemma norm_mul (z w : QExt p δ) : norm (qmul z w) = norm z * norm w := by
  simp only [norm, qmul]
  ring

lemma norm_conj (z : QExt p δ) : norm (conj z) = norm z := by
  simp only [norm, conj]; ring

lemma norm_neg (z : QExt p δ) : norm (qneg z) = norm z := by
  simp only [norm, qneg]; ring

lemma conj_conj (z : QExt p δ) : conj (conj z) = z := by
  ext <;> simp [conj]

lemma conj_mul (z w : QExt p δ) : conj (qmul z w) = qmul (conj z) (conj w) := by
  ext <;> simp [conj, qmul] <;> ring

lemma qmul_assoc (x y z : QExt p δ) : qmul (qmul x y) z = qmul x (qmul y z) := by
  ext <;> simp [qmul] <;> ring

lemma qmul_comm (x y : QExt p δ) : qmul x y = qmul y x := by
  ext <;> simp [qmul] <;> ring

lemma qone_mul (x : QExt p δ) : qmul qone x = x := by
  ext <;> simp [qone, qmul]

lemma qmul_one (x : QExt p δ) : qmul x qone = x := by
  ext <;> simp [qone, qmul]

lemma norm_eq_zero_iff (hns : ¬ IsSquare δ) (z : QExt p δ) :
    norm z = 0 ↔ z = qzero := by
  constructor
  · intro h
    by_cases him : z.im = 0
    · simp only [norm, him, sq, mul_zero, sub_zero, mul_eq_zero, or_self] at h
      ext <;> simp [qzero, h, him]
    · exfalso
      apply hns
      refine ⟨z.re * z.im⁻¹, ?_⟩
      have h1 : z.re ^ 2 = δ * z.im ^ 2 := sub_eq_zero.mp h
      have him2 : z.im ^ 2 ≠ 0 := pow_ne_zero 2 him
      field_simp [him]
      have h2 : δ * z.im ^ 2 = z.re ^ 2 := h1.symm
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using h2
  · rintro rfl; simp [norm, qzero]

/-- Multiplicative inverse in `QExt p δ` when `norm z ≠ 0`. -/
def qinv (z : QExt p δ) : QExt p δ :=
  ⟨z.re * (norm z)⁻¹, -z.im * (norm z)⁻¹⟩

lemma qmul_qinv (z : QExt p δ) (hz : norm z ≠ 0) : qmul z (qinv z) = qone := by
  ext
  · simp only [qmul, qinv, qone]
    have : z.re * (z.re * (norm z)⁻¹) + δ * z.im * (-z.im * (norm z)⁻¹) =
        (z.re ^ 2 - δ * z.im ^ 2) * (norm z)⁻¹ := by ring
    rw [this, ← norm, mul_inv_cancel₀ hz]
  · simp only [qmul, qinv, qone]; ring

lemma qinv_qmul (z : QExt p δ) (hz : norm z ≠ 0) : qmul (qinv z) z = qone := by
  rw [qmul_comm]; exact qmul_qinv z hz

lemma norm_qinv (z : QExt p δ) (hz : norm z ≠ 0) : norm (qinv z) = (norm z)⁻¹ := by
  have h1 : norm z * norm (qinv z) = 1 := by
    rw [← norm_mul, qmul_qinv z hz]; simp [norm, qone]
  exact eq_inv_of_mul_eq_one_right h1

/-- Convert `z : QExt p δ` to its vector `![z.re, z.im] : Fin 2 → ZMod p`. -/
def toVec (z : QExt p δ) : Fin 2 → ZMod p := ![z.re, z.im]

/-- 2×2 matrix of left multiplication by `z` on `QExt p δ`. -/
def mulMat (z : QExt p δ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![z.re, δ * z.im; z.im, z.re]

/-- 2×2 matrix of Galois conjugation `(a, b) ↦ (a, -b)`. -/
def conjMat : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, 0; 0, -1]

lemma mulMat_mulVec (z w : QExt p δ) :
    Matrix.mulVec (mulMat z) (toVec w) = toVec (qmul z w) := by
  ext i; fin_cases i <;> simp [mulMat, toVec, qmul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma conjMat_mulVec (w : QExt p δ) :
    Matrix.mulVec (conjMat (p := p)) (toVec w) = toVec (conj w) := by
  ext i; fin_cases i <;> simp [conjMat, toVec, conj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mulMat_mul (z w : QExt p δ) : mulMat z * mulMat w = mulMat (qmul z w) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mulMat, qmul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mulMat_one : mulMat (qone (p := p) (δ := δ)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mulMat, qone]

lemma conjMat_sq : conjMat (p := p) * conjMat (p := p) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma conjMat_mulMat (z : QExt p δ) :
    conjMat * mulMat z = mulMat (conj z) * conjMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mulMat, conjMat, conj, Matrix.mul_apply, Fin.sum_univ_two]

/-- `mulMat z` as a unit in `GL(2, ZMod p)` when `norm z ≠ 0`. -/
def mulGL (z : QExt p δ) (hz : norm z ≠ 0) : GL2 p where
  val := mulMat z
  inv := mulMat (qinv z)
  val_inv := by rw [mulMat_mul, qmul_qinv z hz, mulMat_one]
  inv_val := by rw [mulMat_mul, qinv_qmul z hz, mulMat_one]

/-- `conjMat` as a unit in `GL(2, ZMod p)`. -/
def conjGL : GL2 p where
  val := conjMat
  inv := conjMat
  val_inv := conjMat_sq
  inv_val := conjMat_sq

lemma mulGL_mul (z w : QExt p δ) (hz : norm z ≠ 0) (hw : norm w ≠ 0) :
    mulGL z hz * mulGL w hw = mulGL (qmul z w) (by rw [norm_mul]; exact mul_ne_zero hz hw) := by
  apply Units.ext; exact mulMat_mul z w

lemma mulGL_inv (z : QExt p δ) (hz : norm z ≠ 0) :
    (mulGL z hz)⁻¹ = mulGL (qinv z) (by rw [norm_qinv z hz]; exact inv_ne_zero hz) := by
  apply Units.ext; rfl

lemma conjGL_mulGL (z : QExt p δ) (hz : norm z ≠ 0) :
    conjGL * mulGL z hz = mulGL (conj z) (by rw [norm_conj]; exact hz) * conjGL := by
  apply Units.ext; exact conjMat_mulMat z

lemma conjGL_sq : (conjGL (p := p)) * conjGL = 1 := by
  apply Units.ext; exact conjMat_sq

lemma conjGL_inv : (conjGL (p := p))⁻¹ = conjGL := by
  apply Units.ext; rfl

/-- Over an odd prime field `ZMod p`, there always exists a non-square `δ : ZMod p`. -/
lemma exists_nonsquare (hp : p ≠ 2) : ∃ δ : ZMod p, ¬ IsSquare δ := by
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := congrArg (· + 1) h
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hp_prime : Nat.Prime p := Fact.out
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := hp_prime.two_le
    omega
  have hnotinj : ¬ Function.Injective (fun x : ZMod p => x * x) := by
    intro hinj
    exact h1ne (hinj (by ring))
  have hnotsurj : ¬ Function.Surjective (fun x : ZMod p => x * x) := by
    intro hsurj
    exact hnotinj ((Finite.injective_iff_surjective).mpr hsurj)
  rw [Function.Surjective, not_forall] at hnotsurj
  rcases hnotsurj with ⟨δ, hδ⟩
  refine ⟨δ, ?_⟩
  rintro ⟨r, hr⟩
  exact hδ ⟨r, hr.symm⟩

end QExt
end QExt

/-!
## Norm Subgroups `Tcyc` and `Tdih` and the Shared-Orbit Rook-Placement Theorem
-/

section NormSubgroups

variable {p : ℕ} [Fact p.Prime] {δ : ZMod p}

/-- Clean version of `exists_norm_eq` requiring `δ ≠ 0`. -/
lemma exists_norm_eq' (hδ : δ ≠ 0) (c : ZMod p) :
    ∃ z : QExt p δ, QExt.norm z = c := by
  classical
  let S1 : Finset (ZMod p) := Finset.univ.image (fun a : ZMod p => a ^ 2)
  let S2 : Finset (ZMod p) := Finset.univ.image (fun b : ZMod p => c + δ * b ^ 2)
  have hcard1 : 2 * S1.card ≥ p + 1 := by
    have hsum : ∑ y ∈ S1, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = y)).card = p := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ (α := ZMod p) using 1
        · congr 1; ext a; simp [S1]
        · exact (ZMod.card p).symm
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    have h0mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hfib0 : (Finset.univ.filter (fun a : ZMod p => a ^ 2 = 0)).card = 1 := by
      have : Finset.univ.filter (fun a : ZMod p => a ^ 2 = 0) = {0} := by
        ext a; simp [sq_eq_zero_iff]
      rw [this, Finset.card_singleton]
    have hfib_le2 : ∀ y ∈ S1, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = y)).card ≤ 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      have hsub : Finset.univ.filter (fun a : ZMod p => a ^ 2 = r ^ 2) ⊆ {r, -r} := by
        intro a ha
        have hsq : a ^ 2 = r ^ 2 := (Finset.mem_filter.mp ha).2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le r {-r}).trans (by simp))
    have hbound_sum : ∑ y ∈ S1, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = y)).card ≤
        1 + 2 * (S1.card - 1) := by
      rw [← Finset.add_sum_erase _ _ h0mem, hfib0]
      have hle : ∑ y ∈ S1.erase 0, (Finset.univ.filter (fun a : ZMod p => a ^ 2 = y)).card ≤
          ∑ _y ∈ S1.erase 0, 2 :=
        Finset.sum_le_sum (fun y hy => hfib_le2 y (Finset.mem_of_mem_erase hy))
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at hle
      linarith
    have hbound : p ≤ 1 + 2 * (S1.card - 1) := by linarith [hsum, hbound_sum]
    have hS1pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  have hS2_eq : S2 = S1.image (fun x : ZMod p => c + δ * x) := by
    ext y; simp [S1, S2]
  have hinj : Function.Injective (fun x : ZMod p => c + δ * x) := fun x1 x2 h =>
    mul_left_cancel₀ hδ (add_left_cancel h)
  have hcard2 : S2.card = S1.card := by rw [hS2_eq, Finset.card_image_of_injective _ hinj]
  have hnotdisj : ¬ Disjoint S1 S2 := by
    intro hdisj
    have hle : (S1 ∪ S2).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (S1 ∪ S2)
    rw [Finset.card_union_of_disjoint hdisj, hcard2] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨y, hy1, hy2⟩
  rcases Finset.mem_image.mp hy1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨b, _, hba⟩
  refine ⟨⟨a, b⟩, ?_⟩
  simp only [QExt.norm]
  exact sub_eq_of_eq_add hba.symm

/-- Predicate: `c : ZMod p` lies in `H_N : Subgroup (ZMod p)ˣ` (as a unit). -/
def memNormSubgroup (H_N : Subgroup (ZMod p)ˣ) (c : ZMod p) : Prop :=
  ∃ u : (ZMod p)ˣ, (u : ZMod p) = c ∧ u ∈ H_N

/-- Predicate: `c : ZMod p` lies in `H_N` AND is a square in `ZMod p`. -/
def memNormSq (H_N : Subgroup (ZMod p)ˣ) (c : ZMod p) : Prop :=
  memNormSubgroup H_N c ∧ IsSquare c

/-- Predicate: `c : ZMod p` lies in `H_N` AND is NOT a square in `ZMod p`. -/
def memNormNonSq (H_N : Subgroup (ZMod p)ˣ) (c : ZMod p) : Prop :=
  memNormSubgroup H_N c ∧ ¬ IsSquare c

lemma memNormSubgroup_ne_zero {H_N : Subgroup (ZMod p)ˣ} {c : ZMod p}
    (hc : memNormSubgroup H_N c) : c ≠ 0 := by
  rcases hc with ⟨u, rfl, _⟩; exact u.ne_zero

lemma memNormSubgroup_one (H_N : Subgroup (ZMod p)ˣ) : memNormSubgroup H_N (1 : ZMod p) :=
  ⟨1, rfl, H_N.one_mem⟩

lemma memNormSubgroup_mul {H_N : Subgroup (ZMod p)ˣ} {a b : ZMod p}
    (ha : memNormSubgroup H_N a) (hb : memNormSubgroup H_N b) :
    memNormSubgroup H_N (a * b) := by
  rcases ha with ⟨ua, rfl, hua⟩
  rcases hb with ⟨ub, rfl, hub⟩
  exact ⟨ua * ub, rfl, H_N.mul_mem hua hub⟩

lemma memNormSubgroup_inv {H_N : Subgroup (ZMod p)ˣ} {a : ZMod p}
    (ha : memNormSubgroup H_N a) : memNormSubgroup H_N a⁻¹ := by
  rcases ha with ⟨ua, rfl, hua⟩
  exact ⟨ua⁻¹, Units.val_inv_eq_inv_val ua, H_N.inv_mem hua⟩

/-- In the finite field `ZMod p`, the product of two non-squares is a square! -/
lemma nonsquare_mul_nonsquare {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) : IsSquare (a * b) := by
  -- Prove directly in 8 lines using `IsCyclic (ZMod p)ˣ`!
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let ua : (ZMod p)ˣ := Units.mk0 a ha
  let ub : (ZMod p)ˣ := Units.mk0 b hb
  rcases hg ua with ⟨ka, hka⟩
  rcases hg ub with ⟨kb, hkb⟩
  change g ^ ka = ua at hka
  change g ^ kb = ub at hkb
  have heven_of_sq : ∀ (u : (ZMod p)ˣ) (k : ℤ), g ^ k = u → (¬ IsSquare (u : ZMod p)) → Odd k := by
    intro u k hk hnu
    rw [Int.odd_iff]
    by_contra hne
    have hev : Even k := Int.even_iff.mpr (by omega)
    rcases hev with ⟨m, rfl⟩
    apply hnu
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_mul, ← zpow_add, hk]
  have hoa : Odd ka := heven_of_sq ua ka hka (by simpa [ua] using hna)
  have hob : Odd kb := heven_of_sq ub kb hkb (by simpa [ub] using hnb)
  have hev_sum : Even (ka + kb) := Odd.add_odd hoa hob
  rcases hev_sum with ⟨m, hm⟩
  refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
  rw [← Units.val_mul, ← zpow_add, ← hm, zpow_add, hka, hkb]
  simp [ua, ub]

lemma square_mul_nonsquare {a b : ZMod p} (ha : a ≠ 0) (hsa : IsSquare a) (hnb : ¬ IsSquare b) :
    ¬ IsSquare (a * b) := by
  rintro ⟨r, hr⟩
  rcases hsa with ⟨s, rfl⟩
  have hs0 : s ≠ 0 := by intro hs; rw [hs, mul_zero] at ha; exact ha rfl
  apply hnb
  refine ⟨r * s⁻¹, ?_⟩
  have : r * r = (s * s) * b := hr.symm
  field_simp [hs0]
  linear_combination -this

lemma isSquare_inv_iff {a : ZMod p} (ha : a ≠ 0) : IsSquare a⁻¹ ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r⁻¹, ?_⟩
    have hr0 : r ≠ 0 := by
      intro h; rw [h, mul_zero] at hr; exact inv_ne_zero ha hr
    calc a = (a⁻¹)⁻¹ := (inv_inv a).symm
      _ = (r * r)⁻¹ := by rw [hr]
      _ = r⁻¹ * r⁻¹ := by rw [mul_inv]
  · rintro ⟨r, rfl⟩
    exact ⟨r⁻¹, by rw [mul_inv]⟩

/-- Any subgroup `T ≤ GL(2, ZMod p)` is finite (as `GL(2, ZMod p)` is finite), giving a
`Fintype` instance for `T` and hence `Aff2 p T`. -/
noncomputable instance instFintypeSubgroupGL2 {p : ℕ} [NeZero p] (T : Subgroup (GL2 p)) :
    Fintype T :=
  Fintype.ofFinite T

/-- The cyclic-type norm subgroup `Tcyc p δ H_N ≤ GL(2, ZMod p)`:
all multiplication matrices `mulGL z` with `norm z ∈ H_N`. -/
def Tcyc (p : ℕ) [Fact p.Prime] (δ : ZMod p) (H_N : Subgroup (ZMod p)ˣ) : Subgroup (GL2 p) where
  carrier := { M | ∃ (z : QExt p δ) (hz : memNormSubgroup H_N (QExt.norm z)),
    M = QExt.mulGL z (memNormSubgroup_ne_zero hz) }
  mul_mem' := by
    rintro _ _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, rfl⟩
    refine ⟨QExt.qmul z1 z2, ?_, ?_⟩
    · rw [QExt.norm_mul]; exact memNormSubgroup_mul hz1 hz2
    · exact QExt.mulGL_mul z1 z2 _ _
  one_mem' := ⟨QExt.qone, by simpa [QExt.norm, QExt.qone] using memNormSubgroup_one H_N,
    by apply Units.ext; exact QExt.mulMat_one.symm⟩
  inv_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨QExt.qinv z, ?_, ?_⟩
    · rw [QExt.norm_qinv z (memNormSubgroup_ne_zero hz)]; exact memNormSubgroup_inv hz
    · exact QExt.mulGL_inv z _

/-- The dihedral-projective norm subgroup `Tdih p δ H_N ≤ GL(2, ZMod p)`:
`mulGL z` with `norm z ∈ H_N²`, together with `mulGL z * conjGL` with `norm z ∈ H_N \ H_N²`. -/
def Tdih (p : ℕ) [Fact p.Prime] (δ : ZMod p) (H_N : Subgroup (ZMod p)ˣ) : Subgroup (GL2 p) where
  carrier :=
    { M | (∃ (z : QExt p δ) (hz : memNormSq H_N (QExt.norm z)),
            M = QExt.mulGL z (memNormSubgroup_ne_zero hz.1)) ∨
          (∃ (z : QExt p δ) (hz : memNormNonSq H_N (QExt.norm z)),
            M = QExt.mulGL z (memNormSubgroup_ne_zero hz.1) * QExt.conjGL) }
  mul_mem' := by
    rintro _ _ (⟨z1, hz1, rfl⟩ | ⟨z1, hz1, rfl⟩) (⟨z2, hz2, rfl⟩ | ⟨z2, hz2, rfl⟩)
    · left
      refine ⟨QExt.qmul z1 z2, ?_, QExt.mulGL_mul z1 z2 _ _⟩
      rw [QExt.norm_mul]
      exact ⟨memNormSubgroup_mul hz1.1 hz2.1, IsSquare.mul hz1.2 hz2.2⟩
    · right
      refine ⟨QExt.qmul z1 z2, ?_, ?_⟩
      · rw [QExt.norm_mul]
        exact ⟨memNormSubgroup_mul hz1.1 hz2.1,
          square_mul_nonsquare (memNormSubgroup_ne_zero hz1.1) hz1.2 hz2.2⟩
      · rw [← mul_assoc, QExt.mulGL_mul]
    · right
      refine ⟨QExt.qmul z1 (QExt.conj z2), ?_, ?_⟩
      · rw [QExt.norm_mul, QExt.norm_conj]
        exact ⟨memNormSubgroup_mul hz1.1 hz2.1,
          by rw [mul_comm]; exact square_mul_nonsquare (memNormSubgroup_ne_zero hz2.1) hz2.2 hz1.2⟩
      · rw [mul_assoc, QExt.conjGL_mulGL, ← mul_assoc, QExt.mulGL_mul]
    · left
      refine ⟨QExt.qmul z1 (QExt.conj z2), ?_, ?_⟩
      · rw [QExt.norm_mul, QExt.norm_conj]
        exact ⟨memNormSubgroup_mul hz1.1 hz2.1,
          nonsquare_mul_nonsquare (memNormSubgroup_ne_zero hz1.1) (memNormSubgroup_ne_zero hz2.1)
            hz1.2 hz2.2⟩
      · apply Units.ext
        show (QExt.mulMat z1 * QExt.conjMat) * (QExt.mulMat z2 * QExt.conjMat) =
          QExt.mulMat (QExt.qmul z1 (QExt.conj z2))
        calc (QExt.mulMat z1 * QExt.conjMat) * (QExt.mulMat z2 * QExt.conjMat)
            = QExt.mulMat z1 * (QExt.conjMat * QExt.mulMat z2) * QExt.conjMat := by
                simp only [Matrix.mul_assoc]
          _ = QExt.mulMat z1 * (QExt.mulMat (QExt.conj z2) * QExt.conjMat) * QExt.conjMat := by
                rw [QExt.conjMat_mulMat]
          _ = QExt.mulMat z1 * QExt.mulMat (QExt.conj z2) * (QExt.conjMat * QExt.conjMat) := by
                simp only [Matrix.mul_assoc]
          _ = QExt.mulMat (QExt.qmul z1 (QExt.conj z2)) := by
                rw [QExt.conjMat_sq, Matrix.mul_one, QExt.mulMat_mul]
  one_mem' := Or.inl ⟨QExt.qone,
    ⟨by simpa [QExt.norm, QExt.qone] using memNormSubgroup_one H_N,
     by simpa [QExt.norm, QExt.qone] using (IsSquare.one : IsSquare (1 : ZMod p))⟩,
    by apply Units.ext; exact QExt.mulMat_one.symm⟩
  inv_mem' := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · left
      refine ⟨QExt.qinv z, ?_, QExt.mulGL_inv z _⟩
      rw [QExt.norm_qinv z (memNormSubgroup_ne_zero hz.1)]
      exact ⟨memNormSubgroup_inv hz.1, (isSquare_inv_iff (memNormSubgroup_ne_zero hz.1)).mpr hz.2⟩
    · right
      refine ⟨QExt.conj (QExt.qinv z), ?_, ?_⟩
      · rw [QExt.norm_conj, QExt.norm_qinv z (memNormSubgroup_ne_zero hz.1)]
        exact ⟨memNormSubgroup_inv hz.1,
          by rw [isSquare_inv_iff (memNormSubgroup_ne_zero hz.1)]; exact hz.2⟩
      · apply Units.ext
        show (QExt.mulGL z (memNormSubgroup_ne_zero hz.1) * QExt.conjGL)⁻¹.val =
          QExt.mulMat (QExt.conj (QExt.qinv z)) * QExt.conjMat
        rw [mul_inv_rev, QExt.conjGL_inv, QExt.mulGL_inv, QExt.conjGL_mulGL]
        rfl

/-- Build a `Basis2 p` from `e₀ = toVec z₀` (with `z₀.im ≠ 0`) and `e₁ = ![1, 0]`. -/
def basisFromQExt (z₀ : QExt p δ) (hz₀ : z₀.im ≠ 0) : Basis2 p where
  e₀ := QExt.toVec z₀
  e₁ := ![1, 0]
  coord₀ v := v 1 * z₀.im⁻¹
  coord₁ v := v 0 - v 1 * z₀.im⁻¹ * z₀.re
  decomp v := by
    ext i; fin_cases i
    · simp [QExt.toVec]
    · simp [QExt.toVec, mul_assoc, inv_mul_cancel₀ hz₀]
  unique a b h := by
    have h1 : a * z₀.im = 0 := by
      have := congrFun h 1
      simpa [QExt.toVec] using this
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right hz₀
    have h0 : a * z₀.re + b = 0 := by
      have := congrFun h 0
      simpa [QExt.toVec] using this
    rw [ha, zero_mul, zero_add] at h0
    exact ⟨ha, h0⟩

lemma nonsquare_im_ne_zero {z₀ : QExt p δ} (hns : ¬ IsSquare (QExt.norm z₀)) :
    z₀.im ≠ 0 := by
  intro him
  apply hns
  refine ⟨z₀.re, ?_⟩
  simp [QExt.norm, him, sq]

lemma det_mulGL (z : QExt p δ) (hz : QExt.norm z ≠ 0) :
    Matrix.det (QExt.mulGL z hz : Matrix (Fin 2) (Fin 2) (ZMod p)) = QExt.norm z := by
  simp [QExt.mulGL, QExt.mulMat, QExt.norm, Matrix.det_fin_two]; ring

lemma det_mulGL_conjGL (z : QExt p δ) (hz : QExt.norm z ≠ 0) :
    Matrix.det ((QExt.mulGL z hz * QExt.conjGL : GL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      -QExt.norm z := by
  simp [QExt.mulGL, QExt.conjGL, QExt.mulMat, QExt.conjMat, QExt.norm,
    Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Helper: `mulGL z₁ = mulGL z₂` iff `z₁ = z₂`. -/
lemma mulGL_inj {z₁ z₂ : QExt p δ} {h₁ h₂}
    (h : QExt.mulGL z₁ h₁ = QExt.mulGL z₂ h₂) : z₁ = z₂ := by
  have hm : QExt.mulMat z₁ = QExt.mulMat z₂ := congrArg Units.val h
  have h00 := congrFun (congrFun hm 0) 0
  have h10 := congrFun (congrFun hm 1) 0
  ext
  · simpa [QExt.mulMat] using h00
  · simpa [QExt.mulMat] using h10

/-- Helper: `mulGL z₁ ≠ mulGL z₂ * conjGL` when `p ≠ 2` (assuming `norm z₁, norm z₂ ≠ 0`,
or directly comparing the `(0, 0)` and `(1, 1)` entries!). -/
lemma mulGL_ne_mulGL_conjGL (hp : p ≠ 2) {z₁ z₂ : QExt p δ} {h₁ h₂}
    (hnsδ : ¬ IsSquare δ) :
    QExt.mulGL z₁ h₁ ≠ QExt.mulGL z₂ h₂ * QExt.conjGL := by
  intro h
  have hm : QExt.mulMat z₁ = QExt.mulMat z₂ * QExt.conjMat := congrArg Units.val h
  have h00 : z₁.re = z₂.re := by
    have := congrFun (congrFun hm 0) 0
    simpa [QExt.mulMat, QExt.conjMat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : z₁.re = -z₂.re := by
    have := congrFun (congrFun hm 1) 1
    simpa [QExt.mulMat, QExt.conjMat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : z₁.im = z₂.im := by
    have := congrFun (congrFun hm 1) 0
    simpa [QExt.mulMat, QExt.conjMat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : δ * z₁.im = -δ * z₂.im := by
    have := congrFun (congrFun hm 0) 1
    simpa [QExt.mulMat, QExt.conjMat, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hprime : Nat.Prime p := Fact.out
    have := Nat.le_of_dvd (by omega) hdvd
    have := hprime.two_le
    omega
  have hδ0 : δ ≠ 0 := fun h0 => hnsδ ⟨0, by simp [h0]⟩
  have hz2re : z₂.re = 0 := by
    have : (2 : ZMod p) * z₂.re = 0 := by linear_combination h11 - h00
    exact (mul_eq_zero.mp this).resolve_left h2ne
  have hz2im : z₂.im = 0 := by
    have : (2 : ZMod p) * (δ * z₂.im) = 0 := by linear_combination h01 - δ * h10
    have hdim : δ * z₂.im = 0 := (mul_eq_zero.mp this).resolve_left h2ne
    exact (mul_eq_zero.mp hdim).resolve_left hδ0
  have hz2_zero : QExt.norm z₂ = 0 := by simp [QExt.norm, hz2re, hz2im]
  exact h₂ hz2_zero

/-- Helper: `e₀ = toVec z₀` with non-square norm avoids the `S₀`-orbit of `![1, 0]`,
and `![1, 0]` avoids the `S₀·t`-orbit of `![1, 0]`. -/
lemma norm_avoids_line {z w : QExt p δ} (hns : ¬ IsSquare (QExt.norm (QExt.qmul z w)))
    (c : ZMod p) : QExt.toVec (QExt.qmul z w) ≠ c • ![1, 0] := by
  intro h
  have hre : (QExt.qmul z w).re = c := by simpa [QExt.toVec] using congrFun h 0
  have him : (QExt.qmul z w).im = 0 := by simpa [QExt.toVec] using congrFun h 1
  apply hns
  refine ⟨c, ?_⟩
  simp [QExt.norm, hre, him, sq]

/-- **THE SHARED-ORBIT NORM ROOK-PLACEMENT THEOREM**:
Let `p` be an odd prime, `δ : ZMod p` a non-square, `H_N ≤ (ZMod p)ˣ` a subgroup
containing a non-square `η ∈ H_N`, and `z₀ : QExt p δ` an element with `norm z₀`
a non-square. Suppose `σ : ZMod p ≃ ZMod p` satisfies
  `QExt.norm ⟨σ x - x * z₀.re, -x * z₀.im⟩ ∈ H_N`   for every `x : ZMod p`.
Then **BOTH** `Aff2 p (Tcyc p δ H_N)` **AND** `Aff2 p (Tdih p δ H_N)` admit
exact subgroup-anchored `(p, |T|, p)`-factorizations with first factor
`lineSubgroup ![1, 0]`! -/
theorem norm_rook_gives_cyc_and_dih
    (hp : p ≠ 2) (hnsδ : ¬ IsSquare δ)
    (H_N : Subgroup (ZMod p)ˣ)
    (hH_ns : ∃ η : ZMod p, memNormNonSq H_N η)
    (z₀ : QExt p δ) (hz₀_ns : ¬ IsSquare (QExt.norm z₀))
    (σ : ZMod p ≃ ZMod p)
    (hσ : ∀ x : ZMod p, memNormSubgroup H_N (QExt.norm (⟨σ x - x * z₀.re, -x * z₀.im⟩ : QExt p δ))) :
    HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ H_N)) p ∧
    HasSubgroupPmpFactorization (Aff2 p (Tdih p δ H_N)) p := by
  classical
  have hδ0 : δ ≠ 0 := fun h0 => hnsδ ⟨0, by simp [h0]⟩
  rcases hH_ns with ⟨η, hη⟩
  rcases exists_norm_eq' (δ := δ) hδ0 η with ⟨z_t, hzt_norm⟩
  have hzt_ns : memNormNonSq H_N (QExt.norm z_t) := by rw [hzt_norm]; exact hη
  have hz₀_im : z₀.im ≠ 0 := nonsquare_im_ne_zero hz₀_ns
  let B2 := basisFromQExt z₀ hz₀_im
  -- =======================================================================
  -- PART 1: Cyclic-type norm subgroup `Tcyc p δ H_N`
  -- =======================================================================
  have hcyc : HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ H_N)) p := by
    let T := Tcyc p δ H_N
    let S : Subgroup T :=
      { carrier := { r | ∃ (z : QExt p δ) (hz : memNormSq H_N (QExt.norm z)),
            r.1 = QExt.mulGL z (memNormSubgroup_ne_zero hz.1) }
        mul_mem' := by
          rintro r1 r2 ⟨z1, hz1, hr1⟩ ⟨z2, hz2, hr2⟩
          refine ⟨QExt.qmul z1 z2, ?_, ?_⟩
          · rw [QExt.norm_mul]; exact ⟨memNormSubgroup_mul hz1.1 hz2.1, IsSquare.mul hz1.2 hz2.2⟩
          · show (r1 * r2).1 = _; rw [Subgroup.coe_mul, hr1, hr2, QExt.mulGL_mul]
        one_mem' := ⟨QExt.qone,
          ⟨by simpa [QExt.norm, QExt.qone] using memNormSubgroup_one H_N,
           by simpa [QExt.norm, QExt.qone] using (IsSquare.one : IsSquare (1 : ZMod p))⟩,
          by apply Units.ext; exact QExt.mulMat_one.symm⟩
        inv_mem' := by
          rintro r ⟨z, hz, hr⟩
          refine ⟨QExt.qinv z, ?_, ?_⟩
          · rw [QExt.norm_qinv z (memNormSubgroup_ne_zero hz.1)]
            exact ⟨memNormSubgroup_inv hz.1,
              (isSquare_inv_iff (memNormSubgroup_ne_zero hz.1)).mpr hz.2⟩
          · show r⁻¹.1 = _; rw [Subgroup.coe_inv, hr, QExt.mulGL_inv] }
    let t_el : T := ⟨QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1), ⟨z_t, hzt_ns.1, rfl⟩⟩
    have ht_not : t_el ∉ S := by
      rintro ⟨z, hz, hEq⟩
      change QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) = _ at hEq
      have := mulGL_inj hEq
      subst this
      exact hzt_ns.2 hz.2
    have hidx2 : ∀ r : T, r ∈ S ∨ r * t_el⁻¹ ∈ S := by
      intro r
      rcases r.2 with ⟨z, hz, hr⟩
      by_cases hsq : IsSquare (QExt.norm z)
      · left; exact ⟨z, ⟨hz, hsq⟩, hr⟩
      · right
        refine ⟨QExt.qmul z (QExt.qinv z_t), ?_, ?_⟩
        · rw [QExt.norm_mul, QExt.norm_qinv z_t (memNormSubgroup_ne_zero hzt_ns.1)]
          exact ⟨memNormSubgroup_mul hz (memNormSubgroup_inv hzt_ns.1),
            nonsquare_mul_nonsquare (memNormSubgroup_ne_zero hz)
              (inv_ne_zero (memNormSubgroup_ne_zero hzt_ns.1)) hsq
              (by rw [isSquare_inv_iff (memNormSubgroup_ne_zero hzt_ns.1)]; exact hzt_ns.2)⟩
        · apply Units.ext
          show (r.1 * t_el.1⁻¹).val = QExt.mulMat (QExt.qmul z (QExt.qinv z_t))
          rw [hr, show t_el.1 = QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) from rfl,
            QExt.mulGL_inv, QExt.mulGL_mul]
          rfl
    have hnormS : ∀ s : T, s ∈ S → t_el * s * t_el⁻¹ ∈ S := by
      rintro s ⟨z, hz, hs⟩
      -- `Tcyc` is abelian! So `t * s * t⁻¹ = s`.
      have hcomm : t_el * s * t_el⁻¹ = s := by
        apply Subtype.ext; apply Units.ext
        show (t_el.1 * s.1 * t_el.1⁻¹).val = s.1.val
        rw [hs, show t_el.1 = QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) from rfl,
          QExt.mulGL_inv]
        change QExt.mulMat z_t * QExt.mulMat z * QExt.mulMat (QExt.qinv z_t) = QExt.mulMat z
        rw [QExt.mulMat_mul, QExt.mulMat_mul, QExt.qmul_comm z_t z, QExt.qmul_assoc,
          QExt.qmul_qinv z_t (memNormSubgroup_ne_zero hzt_ns.1), QExt.qmul_one]
      rw [hcomm]; exact ⟨z, hz, hs⟩
    let D : Index2Data p T :=
      { S := S
        t := t_el
        ht_not_mem := ht_not
        hindex2 := hidx2
        hS_normal := hnormS
        B2 := B2
        he₀_avoids_S := by
          rintro s ⟨z, hz, hs⟩ c
          show Aff2.act s (QExt.toVec z₀) ≠ c • ![1, 0]
          have hact : Aff2.act s (QExt.toVec z₀) = QExt.toVec (QExt.qmul z z₀) := by
            simp only [Aff2.act, hs]; exact QExt.mulMat_mulVec z z₀
          rw [hact]
          exact norm_avoids_line (by
            rw [QExt.norm_mul]
            exact square_mul_nonsquare (memNormSubgroup_ne_zero hz.1) hz.2 hz₀_ns) c
        he₁_avoids_St := by
          rintro s ⟨z, hz, hs⟩ c
          show Aff2.act (s * t_el) ![1, 0] ≠ c • ![1, 0]
          have h1 : (![1, 0] : Fin 2 → ZMod p) = QExt.toVec (QExt.qone (δ := δ)) := by
            ext i; fin_cases i <;> rfl
          have hact : Aff2.act (s * t_el) ![1, 0] =
              QExt.toVec (QExt.qmul (QExt.qmul z z_t) QExt.qone) := by
            rw [h1]
            simp only [Aff2.act, Subgroup.coe_mul, hs,
              show t_el.1 = QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) from rfl,
              Units.val_mul, QExt.mulGL, QExt.mulMat_mul]
            exact QExt.mulMat_mulVec (QExt.qmul z z_t) QExt.qone
          rw [hact]
          exact norm_avoids_line (by
            rw [QExt.qmul_one, QExt.norm_mul]
            exact square_mul_nonsquare (memNormSubgroup_ne_zero hz.1) hz.2 hzt_ns.2) c }
    -- Construct witness `rOf : ZMod p → T` for `v' = ![1, 0]`!
    let wS (x : ZMod p) : QExt p δ := ⟨σ x - x * z₀.re, -x * z₀.im⟩
    have hwS_norm : ∀ x, memNormSubgroup H_N (QExt.norm (wS x)) := hσ
    let rOf : ZMod p → T := fun x =>
      if hsq : IsSquare (QExt.norm (wS x)) then
        ⟨QExt.mulGL (QExt.qinv (wS x)) (by
          rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
          exact inv_ne_zero (memNormSubgroup_ne_zero (hwS_norm x))),
         ⟨QExt.qinv (wS x), by
            rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
            exact memNormSubgroup_inv (hwS_norm x), rfl⟩⟩
      else
        ⟨QExt.mulGL (QExt.qinv (QExt.qneg (wS x))) (by
          rw [QExt.norm_qinv _ (by rw [QExt.norm_neg]; exact memNormSubgroup_ne_zero (hwS_norm x))]
          rw [QExt.norm_neg]; exact inv_ne_zero (memNormSubgroup_ne_zero (hwS_norm x))),
         ⟨QExt.qinv (QExt.qneg (wS x)), by
            rw [QExt.norm_qinv _ (by rw [QExt.norm_neg]; exact memNormSubgroup_ne_zero (hwS_norm x)),
              QExt.norm_neg]
            exact memNormSubgroup_inv (hwS_norm x), rfl⟩⟩
    have hrook : ∀ x : ZMod p, D.phi ![1, 0] (rOf x) = (x, σ x) := by
      intro x
      have h1 : (![1, 0] : Fin 2 → ZMod p) = QExt.toVec (QExt.qone (δ := δ)) := by
        ext i; fin_cases i <;> rfl
      by_cases hsq : IsSquare (QExt.norm (wS x))
      · have hrS : rOf x ∈ D.S := by
          refine ⟨QExt.qinv (wS x), ?_, by simp [rOf, hsq]⟩
          rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
          exact ⟨memNormSubgroup_inv (hwS_norm x),
            (isSquare_inv_iff (memNormSubgroup_ne_zero (hwS_norm x))).mpr hsq⟩
        have hact : Aff2.act (rOf x)⁻¹ ![1, 0] = QExt.toVec (wS x) := by
          rw [h1]
          have hqinv0 : QExt.norm (QExt.qinv (wS x)) ≠ 0 := by
            rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
            exact inv_ne_zero (memNormSubgroup_ne_zero (hwS_norm x))
          have hrinv : ((rOf x)⁻¹ : T).1 = QExt.mulGL (wS x) (memNormSubgroup_ne_zero (hwS_norm x)) := by
            have hrval : (rOf x).1 = QExt.mulGL (QExt.qinv (wS x)) hqinv0 := by simp [rOf, hsq]
            show ((rOf x).1)⁻¹ = _
            rw [hrval]
            apply inv_eq_of_mul_eq_one_right
            rw [QExt.mulGL_mul]
            apply Units.ext
            show QExt.mulMat (QExt.qmul (QExt.qinv (wS x)) (wS x)) = 1
            rw [QExt.qinv_qmul _ (memNormSubgroup_ne_zero (hwS_norm x)), QExt.mulMat_one]
          simp only [Aff2.act, hrinv, QExt.mulGL]
          rw [QExt.mulMat_mulVec, QExt.qmul_one]
        simp only [Index2Data.phi, if_pos hrS, hact, D, B2, basisFromQExt, QExt.toVec, wS]
        ext <;> (simp [mul_assoc, mul_inv_cancel₀ hz₀_im]; try ring)
      · have hqneg0 : QExt.norm (QExt.qneg (wS x)) ≠ 0 := by
          rw [QExt.norm_neg]; exact memNormSubgroup_ne_zero (hwS_norm x)
        have hqneg_inv0 : QExt.norm (QExt.qinv (QExt.qneg (wS x))) ≠ 0 := by
          rw [QExt.norm_qinv _ hqneg0]; exact inv_ne_zero hqneg0
        have hr_notS : rOf x ∉ D.S := by
          rintro ⟨z, hz, hEq⟩
          have hrval : (rOf x).1 = QExt.mulGL (QExt.qinv (QExt.qneg (wS x))) hqneg_inv0 := by
            simp [rOf, hsq]
          rw [hrval] at hEq
          have hz_eq := mulGL_inj hEq
          subst hz_eq
          have hsq' := hz.2
          rw [QExt.norm_qinv _ hqneg0,
            QExt.norm_neg, isSquare_inv_iff (memNormSubgroup_ne_zero (hwS_norm x))] at hsq'
          exact hsq hsq'
        have hact : Aff2.act (rOf x)⁻¹ ![1, 0] = QExt.toVec (QExt.qneg (wS x)) := by
          rw [h1]
          have hrinv : ((rOf x)⁻¹ : T).1 = QExt.mulGL (QExt.qneg (wS x)) hqneg0 := by
            have hrval : (rOf x).1 = QExt.mulGL (QExt.qinv (QExt.qneg (wS x))) hqneg_inv0 := by
              simp [rOf, hsq]
            show ((rOf x).1)⁻¹ = _
            rw [hrval]
            apply inv_eq_of_mul_eq_one_right
            rw [QExt.mulGL_mul]
            apply Units.ext
            show QExt.mulMat (QExt.qmul (QExt.qinv (QExt.qneg (wS x))) (QExt.qneg (wS x))) = 1
            rw [QExt.qinv_qmul _ hqneg0, QExt.mulMat_one]
          simp only [Aff2.act, hrinv, QExt.mulGL]
          rw [QExt.mulMat_mulVec, QExt.qmul_one]
        simp only [Index2Data.phi, if_neg hr_notS, hact, D, B2, basisFromQExt, QExt.toVec,
          QExt.qneg, wS]
        ext <;> (simp [mul_assoc, mul_inv_cancel₀ hz₀_im]; try ring)
    rcases D.index2_rook_factorization ![1, 0] σ rOf hrook with ⟨A, B, C, hA, hAc, _, hCc, hfac⟩
    exact ⟨Aff2.lineSubgroup ![1, 0], A, B, C, hA, hAc, hCc, hfac⟩
  -- =======================================================================
  -- PART 2: Dihedral-projective norm subgroup `Tdih p δ H_N`
  -- =======================================================================
  have hdih : HasSubgroupPmpFactorization (Aff2 p (Tdih p δ H_N)) p := by
    let T := Tdih p δ H_N
    let S : Subgroup T :=
      { carrier := { r | ∃ (z : QExt p δ) (hz : memNormSq H_N (QExt.norm z)),
            r.1 = QExt.mulGL z (memNormSubgroup_ne_zero hz.1) }
        mul_mem' := by
          rintro r1 r2 ⟨z1, hz1, hr1⟩ ⟨z2, hz2, hr2⟩
          refine ⟨QExt.qmul z1 z2, ?_, ?_⟩
          · rw [QExt.norm_mul]; exact ⟨memNormSubgroup_mul hz1.1 hz2.1, IsSquare.mul hz1.2 hz2.2⟩
          · show (r1 * r2).1 = _; rw [Subgroup.coe_mul, hr1, hr2, QExt.mulGL_mul]
        one_mem' := ⟨QExt.qone,
          ⟨by simpa [QExt.norm, QExt.qone] using memNormSubgroup_one H_N,
           by simpa [QExt.norm, QExt.qone] using (IsSquare.one : IsSquare (1 : ZMod p))⟩,
          by apply Units.ext; exact QExt.mulMat_one.symm⟩
        inv_mem' := by
          rintro r ⟨z, hz, hr⟩
          refine ⟨QExt.qinv z, ?_, ?_⟩
          · rw [QExt.norm_qinv z (memNormSubgroup_ne_zero hz.1)]
            exact ⟨memNormSubgroup_inv hz.1,
              (isSquare_inv_iff (memNormSubgroup_ne_zero hz.1)).mpr hz.2⟩
          · show r⁻¹.1 = _; rw [Subgroup.coe_inv, hr, QExt.mulGL_inv] }
    let t_el : T := ⟨QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) * QExt.conjGL,
      Or.inr ⟨z_t, hzt_ns, rfl⟩⟩
    have ht_not : t_el ∉ S := by
      rintro ⟨z, hz, hEq⟩
      exact mulGL_ne_mulGL_conjGL hp hnsδ hEq.symm
    have hidx2 : ∀ r : T, r ∈ S ∨ r * t_el⁻¹ ∈ S := by
      intro r
      rcases r.2 with ⟨z, hz, hr⟩ | ⟨z, hz, hr⟩
      · left; exact ⟨z, hz, hr⟩
      · right
        refine ⟨QExt.qmul z (QExt.qinv z_t), ?_, ?_⟩
        · rw [QExt.norm_mul, QExt.norm_qinv z_t (memNormSubgroup_ne_zero hzt_ns.1)]
          exact ⟨memNormSubgroup_mul hz.1 (memNormSubgroup_inv hzt_ns.1),
            nonsquare_mul_nonsquare (memNormSubgroup_ne_zero hz.1)
              (inv_ne_zero (memNormSubgroup_ne_zero hzt_ns.1)) hz.2
              (by rw [isSquare_inv_iff (memNormSubgroup_ne_zero hzt_ns.1)]; exact hzt_ns.2)⟩
        · apply Units.ext
          show (r.1 * t_el.1⁻¹).val = QExt.mulMat (QExt.qmul z (QExt.qinv z_t))
          rw [hr, show t_el.1 = QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) * QExt.conjGL from rfl,
            mul_inv_rev, QExt.conjGL_inv, QExt.mulGL_inv]
          change (QExt.mulMat z * QExt.conjMat) * (QExt.conjMat * QExt.mulMat (QExt.qinv z_t)) =
            QExt.mulMat (QExt.qmul z (QExt.qinv z_t))
          calc (QExt.mulMat z * QExt.conjMat) * (QExt.conjMat * QExt.mulMat (QExt.qinv z_t))
              = QExt.mulMat z * (QExt.conjMat * QExt.conjMat) * QExt.mulMat (QExt.qinv z_t) := by
                  simp only [Matrix.mul_assoc]
            _ = QExt.mulMat (QExt.qmul z (QExt.qinv z_t)) := by
                  rw [QExt.conjMat_sq, Matrix.mul_one, QExt.mulMat_mul]
    have hnormS : ∀ s : T, s ∈ S → t_el * s * t_el⁻¹ ∈ S := by
      rintro s ⟨z, hz, hs⟩
      refine ⟨QExt.conj z, ⟨by rw [QExt.norm_conj]; exact hz.1,
        by rw [QExt.norm_conj]; exact hz.2⟩, ?_⟩
      apply Units.ext
      show (t_el.1 * s.1 * t_el.1⁻¹).val = QExt.mulMat (QExt.conj z)
      rw [hs, show t_el.1 = QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) * QExt.conjGL from rfl,
        mul_inv_rev, QExt.conjGL_inv, QExt.mulGL_inv]
      change (QExt.mulMat z_t * QExt.conjMat) * QExt.mulMat z *
          (QExt.conjMat * QExt.mulMat (QExt.qinv z_t)) = QExt.mulMat (QExt.conj z)
      calc (QExt.mulMat z_t * QExt.conjMat) * QExt.mulMat z *
              (QExt.conjMat * QExt.mulMat (QExt.qinv z_t))
          = QExt.mulMat z_t * (QExt.conjMat * QExt.mulMat z) * QExt.conjMat *
              QExt.mulMat (QExt.qinv z_t) := by simp only [Matrix.mul_assoc]
        _ = QExt.mulMat z_t * (QExt.mulMat (QExt.conj z) * QExt.conjMat) * QExt.conjMat *
              QExt.mulMat (QExt.qinv z_t) := by rw [QExt.conjMat_mulMat]
        _ = QExt.mulMat z_t * QExt.mulMat (QExt.conj z) * (QExt.conjMat * QExt.conjMat) *
              QExt.mulMat (QExt.qinv z_t) := by simp only [Matrix.mul_assoc]
        _ = QExt.mulMat (QExt.qmul (QExt.qmul z_t (QExt.conj z)) (QExt.qinv z_t)) := by
              rw [QExt.conjMat_sq, Matrix.mul_one, QExt.mulMat_mul, QExt.mulMat_mul]
        _ = QExt.mulMat (QExt.conj z) := by
              congr 1
              rw [QExt.qmul_comm z_t, QExt.qmul_assoc,
                QExt.qmul_qinv z_t (memNormSubgroup_ne_zero hzt_ns.1), QExt.qmul_one]
    let D : Index2Data p T :=
      { S := S
        t := t_el
        ht_not_mem := ht_not
        hindex2 := hidx2
        hS_normal := hnormS
        B2 := B2
        he₀_avoids_S := by
          rintro s ⟨z, hz, hs⟩ c
          show Aff2.act s (QExt.toVec z₀) ≠ c • ![1, 0]
          have hact : Aff2.act s (QExt.toVec z₀) = QExt.toVec (QExt.qmul z z₀) := by
            simp only [Aff2.act, hs]; exact QExt.mulMat_mulVec z z₀
          rw [hact]
          exact norm_avoids_line (by
            rw [QExt.norm_mul]
            exact square_mul_nonsquare (memNormSubgroup_ne_zero hz.1) hz.2 hz₀_ns) c
        he₁_avoids_St := by
          rintro s ⟨z, hz, hs⟩ c
          show Aff2.act (s * t_el) ![1, 0] ≠ c • ![1, 0]
          have h1 : (![1, 0] : Fin 2 → ZMod p) = QExt.toVec (QExt.qone (δ := δ)) := by
            ext i; fin_cases i <;> rfl
          have hact : Aff2.act (s * t_el) ![1, 0] =
              QExt.toVec (QExt.qmul (QExt.qmul z z_t) (QExt.conj QExt.qone)) := by
            rw [h1]
            have hst : (s * t_el).1 = QExt.mulGL (QExt.qmul z z_t)
                (by
                  rw [QExt.norm_mul]
                  exact mul_ne_zero (memNormSubgroup_ne_zero hz.1)
                    (memNormSubgroup_ne_zero hzt_ns.1)) * QExt.conjGL := by
              rw [Subgroup.coe_mul, hs,
                show t_el.1 = QExt.mulGL z_t (memNormSubgroup_ne_zero hzt_ns.1) * QExt.conjGL from rfl,
                ← mul_assoc, QExt.mulGL_mul]
            simp only [Aff2.act, hst, Units.val_mul, QExt.mulGL, QExt.conjGL, ← Matrix.mulVec_mulVec]
            rw [QExt.conjMat_mulVec]
            exact QExt.mulMat_mulVec _ _
          rw [hact]
          have hcq1 : QExt.conj (QExt.qone (p := p) (δ := δ)) = QExt.qone := by
            ext <;> simp [QExt.conj, QExt.qone]
          rw [hcq1]
          exact norm_avoids_line (by
            rw [QExt.qmul_one, QExt.norm_mul]
            exact square_mul_nonsquare (memNormSubgroup_ne_zero hz.1) hz.2 hzt_ns.2) c }
    -- Construct witness `rOf : ZMod p → T` for `v' = ![1, 0]`!
    let wS (x : ZMod p) : QExt p δ := ⟨σ x - x * z₀.re, -x * z₀.im⟩
    have hwS_norm : ∀ x, memNormSubgroup H_N (QExt.norm (wS x)) := hσ
    let rOf : ZMod p → T := fun x =>
      if hsq : IsSquare (QExt.norm (wS x)) then
        ⟨QExt.mulGL (QExt.qinv (wS x)) (by
          rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
          exact inv_ne_zero (memNormSubgroup_ne_zero (hwS_norm x))),
         Or.inl ⟨QExt.qinv (wS x), by
            rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
            exact ⟨memNormSubgroup_inv (hwS_norm x),
              (isSquare_inv_iff (memNormSubgroup_ne_zero (hwS_norm x))).mpr hsq⟩, rfl⟩⟩
      else
        -- Put `z = qinv (conj (qneg (wS x)))`, `r = mulGL z * conjGL`!
        -- Then `r⁻¹ = conjGL * mulGL (conj (qneg (wS x))) = mulGL (qneg (wS x)) * conjGL`,
        -- so `r⁻¹ • (1, 0) = qneg (wS x) * conj(1) = qneg (wS x)`!!
        let wn := QExt.conj (QExt.qneg (wS x))
        have hwn : memNormNonSq H_N (QExt.norm wn) := by
          refine ⟨?_, ?_⟩
          · rw [QExt.norm_conj, QExt.norm_neg]; exact hwS_norm x
          · rw [QExt.norm_conj, QExt.norm_neg]; exact hsq
        ⟨QExt.mulGL (QExt.qinv wn) (by
            rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero hwn.1)]
            exact inv_ne_zero (memNormSubgroup_ne_zero hwn.1)) * QExt.conjGL,
         Or.inr ⟨QExt.qinv wn, by
            rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero hwn.1)]
            exact ⟨memNormSubgroup_inv hwn.1,
              by rw [isSquare_inv_iff (memNormSubgroup_ne_zero hwn.1)]; exact hwn.2⟩, rfl⟩⟩
    have hrook : ∀ x : ZMod p, D.phi ![1, 0] (rOf x) = (x, σ x) := by
      intro x
      have h1 : (![1, 0] : Fin 2 → ZMod p) = QExt.toVec (QExt.qone (δ := δ)) := by
        ext i; fin_cases i <;> rfl
      by_cases hsq : IsSquare (QExt.norm (wS x))
      · have hrS : rOf x ∈ D.S := by
          refine ⟨QExt.qinv (wS x), ?_, by simp [rOf, hsq]⟩
          rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
          exact ⟨memNormSubgroup_inv (hwS_norm x),
            (isSquare_inv_iff (memNormSubgroup_ne_zero (hwS_norm x))).mpr hsq⟩
        have hact : Aff2.act (rOf x)⁻¹ ![1, 0] = QExt.toVec (wS x) := by
          rw [h1]
          have hqinv0 : QExt.norm (QExt.qinv (wS x)) ≠ 0 := by
            rw [QExt.norm_qinv _ (memNormSubgroup_ne_zero (hwS_norm x))]
            exact inv_ne_zero (memNormSubgroup_ne_zero (hwS_norm x))
          have hrinv : ((rOf x)⁻¹ : T).1 =
              QExt.mulGL (wS x) (memNormSubgroup_ne_zero (hwS_norm x)) := by
            have hrval : (rOf x).1 = QExt.mulGL (QExt.qinv (wS x)) hqinv0 := by simp [rOf, hsq]
            show ((rOf x).1)⁻¹ = _
            rw [hrval]
            apply inv_eq_of_mul_eq_one_right
            rw [QExt.mulGL_mul]
            apply Units.ext
            show QExt.mulMat (QExt.qmul (QExt.qinv (wS x)) (wS x)) = 1
            rw [QExt.qinv_qmul _ (memNormSubgroup_ne_zero (hwS_norm x)), QExt.mulMat_one]
          simp only [Aff2.act, hrinv, QExt.mulGL]
          rw [QExt.mulMat_mulVec, QExt.qmul_one]
        simp only [Index2Data.phi, if_pos hrS, hact, D, B2, basisFromQExt, QExt.toVec, wS]
        ext <;> (simp [mul_assoc, mul_inv_cancel₀ hz₀_im]; try ring)
      · let wn := QExt.conj (QExt.qneg (wS x))
        have hwn0 : QExt.norm wn ≠ 0 := by
          rw [QExt.norm_conj, QExt.norm_neg]; exact memNormSubgroup_ne_zero (hwS_norm x)
        have hwn_inv0 : QExt.norm (QExt.qinv wn) ≠ 0 := by
          rw [QExt.norm_qinv _ hwn0]; exact inv_ne_zero hwn0
        have hr_notS : rOf x ∉ D.S := by
          rintro ⟨z, hz, hEq⟩
          have hrval : (rOf x).1 = QExt.mulGL (QExt.qinv wn) hwn_inv0 *
              QExt.conjGL := by simp [rOf, hsq, wn]
          rw [hrval] at hEq
          exact mulGL_ne_mulGL_conjGL hp hnsδ hEq.symm
        have hact : Aff2.act (rOf x)⁻¹ ![1, 0] = QExt.toVec (QExt.qneg (wS x)) := by
          rw [h1]
          have hrinv : ((rOf x)⁻¹ : T).1 =
              QExt.mulGL (QExt.qneg (wS x)) (by rw [QExt.norm_neg]; exact memNormSubgroup_ne_zero (hwS_norm x)) *
              QExt.conjGL := by
            have hrval : (rOf x).1 = QExt.mulGL (QExt.qinv wn) hwn_inv0 * QExt.conjGL := by
              simp [rOf, hsq, wn]
            show ((rOf x).1)⁻¹ = _
            rw [hrval, mul_inv_rev, QExt.conjGL_inv]
            have hinv_inv : (QExt.mulGL (QExt.qinv wn) hwn_inv0)⁻¹ = QExt.mulGL wn hwn0 := by
              apply inv_eq_of_mul_eq_one_right
              rw [QExt.mulGL_mul]
              apply Units.ext
              show QExt.mulMat (QExt.qmul (QExt.qinv wn) wn) = 1
              rw [QExt.qinv_qmul _ hwn0, QExt.mulMat_one]
            rw [hinv_inv, QExt.conjGL_mulGL]
            apply Units.ext
            show QExt.mulMat (QExt.conj wn) * QExt.conjMat =
              QExt.mulMat (QExt.qneg (wS x)) * QExt.conjMat
            rw [show QExt.conj wn = QExt.qneg (wS x) from QExt.conj_conj (QExt.qneg (wS x))]
          simp only [Aff2.act, hrinv, Units.val_mul, QExt.mulGL, QExt.conjGL, ← Matrix.mulVec_mulVec]
          rw [QExt.conjMat_mulVec, QExt.mulMat_mulVec]
          have hcq1 : QExt.conj (QExt.qone (p := p) (δ := δ)) = QExt.qone := by
            ext <;> simp [QExt.conj, QExt.qone]
          rw [hcq1, QExt.qmul_one]
        simp only [Index2Data.phi, if_neg hr_notS, hact, D, B2, basisFromQExt, QExt.toVec,
          QExt.qneg, wS]
        ext <;> (simp [mul_assoc, mul_inv_cancel₀ hz₀_im]; try ring)
    rcases D.index2_rook_factorization ![1, 0] σ rOf hrook with ⟨A, B, C, hA, hAc, _, hCc, hfac⟩
    exact ⟨Aff2.lineSubgroup ![1, 0], A, B, C, hA, hAc, hCc, hfac⟩
  exact ⟨hcyc, hdih⟩

/-- **FULL AFFINE FROBENIUS FACTORIZATION THEOREM (ALL ODD PRIMES `p`)**:
For every odd prime `p`, taking `H_N = ⊤` (`(ZMod p)ˣ`) and the explicit
derangement `σ(x) = x + 1` gives closed-form subgroup-anchored
`(p, p² - 1, p)`-factorizations of BOTH the full transitive Frobenius group
`F_{p²} ⋊ F_{p²}ˣ` (`Aff2 p (Tcyc p δ ⊤)`) AND its dihedral-projective twin
`Aff2 p (Tdih p δ ⊤)`. -/
theorem full_affine_and_dihedral_pmp_factorization
    (hp : p ≠ 2) (hnsδ : ¬ IsSquare δ) :
    HasSubgroupPmpFactorization (Aff2 p (Tcyc p δ ⊤)) p ∧
    HasSubgroupPmpFactorization (Aff2 p (Tdih p δ ⊤)) p := by
  have hδ0 : δ ≠ 0 := fun h0 => hnsδ ⟨0, by simp [h0]⟩
  -- Pick `z₀` with `norm z₀ = δ` (which is a non-square!)
  rcases exists_norm_eq' (δ := δ) hδ0 δ with ⟨z₀, hz₀_norm⟩
  have hz₀_ns : ¬ IsSquare (QExt.norm z₀) := by rw [hz₀_norm]; exact hnsδ
  have hH_ns : ∃ η : ZMod p, memNormNonSq (⊤ : Subgroup (ZMod p)ˣ) η :=
    ⟨δ, ⟨⟨Units.mk0 δ hδ0, rfl, Subgroup.mem_top _⟩, hnsδ⟩⟩
  -- Explicit derangement `σ(x) = x + 1`!
  let σ : ZMod p ≃ ZMod p := Equiv.addRight (1 : ZMod p)
  apply norm_rook_gives_cyc_and_dih hp hnsδ ⊤ hH_ns z₀ hz₀_ns σ
  intro x
  -- Since `z₀.im ≠ 0`, `⟨(x + 1) - x * z₀.re, -x * z₀.im⟩ ≠ (0, 0)` for ALL `x : ZMod p`!
  have hne0 : (⟨σ x - x * z₀.re, -x * z₀.im⟩ : QExt p δ) ≠ QExt.qzero := by
    intro h
    have hre : x + 1 - x * z₀.re = 0 := by simpa [σ, QExt.qzero] using congrArg QExt.re h
    have him : -x * z₀.im = 0 := by simpa [QExt.qzero] using congrArg QExt.im h
    have hz0im : z₀.im ≠ 0 := nonsquare_im_ne_zero hz₀_ns
    have hx0 : x = 0 := by
      have := (mul_eq_zero.mp him).resolve_right hz0im
      exact neg_eq_zero.mp this
    rw [hx0] at hre
    simp at hre
  have hnorm_ne0 : QExt.norm (⟨σ x - x * z₀.re, -x * z₀.im⟩ : QExt p δ) ≠ 0 :=
    mt (QExt.norm_eq_zero_iff hnsδ _).mp hne0
  exact ⟨Units.mk0 _ hnorm_ne0, rfl, Subgroup.mem_top _⟩

end NormSubgroups
end PmpFactorizations
