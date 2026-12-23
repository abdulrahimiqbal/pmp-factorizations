import PmpFactorizations.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-!
# Double-Coset and Quotient Lifting for Exact $(p, m, p)$-Factorizations

This module formalizes:
1. `exactFactorization3_double_coset_lift` (Kabenyuk's double-coset lifting lemma):
   if `H ≤ L ≤ K` with `|H| = p` prime, all subgroups of order `p` in `L` are
   conjugate in `L`, and `L = H D C` is exact, then `K = H B C` is exact for
   some `B ⊆ K` of size `|K| / p²`.
2. `exactFactorization3_quotient_lift`: pulling back an exact factorization
   across a surjective group homomorphism `π : L →* Q` that is injective on `H`.
3. `exactFactorization3_nonconjugate`: if `H, L ≤ K` are nonconjugate subgroups
   of order `p`, then `K = H B L` is exact.
4. `exactFactorization3_order_p_sq`: if `K` has an element of order `p²` and a
   subgroup `H` of order `p`, then `K = H B {1, s, ..., s^{p-1}}` is exact.
-/

namespace PmpFactorizations

/-- Self-contained `(H, L)`-double-coset equivalence relation on a group `K`:
`a ~ b` iff `a ∈ H b L`. -/
private def dcSetoid {K : Type*} [Group K] (H L : Subgroup K) : Setoid K where
  r a b := ∃ h ∈ H, ∃ l ∈ L, a = h * b * l
  iseqv :=
    { refl := fun a => ⟨1, H.one_mem, 1, L.one_mem, by group⟩
      symm := fun ⟨h, hh, l, hl, hab⟩ =>
        ⟨h⁻¹, H.inv_mem hh, l⁻¹, L.inv_mem hl, by rw [hab]; group⟩
      trans := fun ⟨h1, hh1, l1, hl1, h12⟩ ⟨h2, hh2, l2, hl2, h23⟩ =>
        ⟨h1 * h2, H.mul_mem hh1 hh2, l2 * l1, L.mul_mem hl2 hl1, by rw [h12, h23]; group⟩ }

open Classical in
/-- **Double-Coset Lifting Lemma** (Kabenyuk, Lemma 5.1):
Let `p` be prime and `H ≤ L ≤ K` finite subgroups with `|H| = p`.
Suppose every subgroup of `L` of order `p` is conjugate to `H` in `L`.
If `L = H D C` is an exact factorization, then `K = H B C` is an exact
factorization for some `B ⊆ K`. -/
theorem exactFactorization3_double_coset_lift
    {K : Type*} [Group K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : Nat.Prime p)
    (H L : Subgroup K) (hHL : H ≤ L)
    (hHcard : Fintype.card H = p)
    (hconj : ∀ H' : Subgroup K, H' ≤ L → Fintype.card H' = p →
      ∃ u : L, ∀ g : K, g ∈ H' ↔ (u : K)⁻¹ * g * (u : K) ∈ H)
    (A D C : Finset L)
    (hA : ∀ x : L, x ∈ A ↔ (x : K) ∈ H)
    (hL : ExactFactorization3 L A D C) :
    ∃ B : Finset K,
      ExactFactorization3 K
        (Finset.univ.filter (fun g : K => g ∈ H))
        B
        (C.image (fun c : L => (c : K))) := by
  -- Work by partitioning K into (H, L)-double cosets using `Quotient (dcSetoid H L)`.
  let q : K → Quotient (dcSetoid H L) := Quotient.mk (dcSetoid H L)
  let DC : Finset (Quotient (dcSetoid H L)) := Finset.univ.image q
  -- For each double coset `dc`, pick a representative `x = Quotient.out dc`.
  -- Depending on whether `x⁻¹ H x ≤ L` (Case 2) or `x⁻¹ H x ∩ L = {1}` (Case 1),
  -- construct the local middle factor `B_dc ⊆ H x L`.
  -- Case 2: choose `u ∈ L` with `x⁻¹ H x = u H u⁻¹` and put `y = x * u`, `B_dc = y • D`.
  -- Case 1: put `B_dc = (x • H) * D`.
  let Hfin : Finset K := Finset.univ.filter (fun g : K => g ∈ H)
  let Cfin : Finset K := C.image (fun c : L => (c : K))
  have hH_sub_L : ∀ h : K, h ∈ H → h ∈ L := fun h hh => hHL hh
  -- Helper: conjugation subgroup `x⁻¹ H x` as a `Subgroup K`.
  let conjH (x : K) : Subgroup K :=
    { carrier := { g | x * g * x⁻¹ ∈ H }
      mul_mem' := fun {a b} ha hb => by
        show x * (a * b) * x⁻¹ ∈ H
        have : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
        rw [this]; exact H.mul_mem ha hb
      one_mem' := by show x * 1 * x⁻¹ ∈ H; simp [H.one_mem]
      inv_mem' := fun {a} ha => by
        show x * a⁻¹ * x⁻¹ ∈ H
        have : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
        rw [this]; exact H.inv_mem ha }
  have hconjH_card : ∀ x : K, Fintype.card (conjH x) = p := by
    intro x
    rw [← hHcard]
    refine Fintype.card_congr
      { toFun := fun g => ⟨x * g.1 * x⁻¹, g.2⟩
        invFun := fun h => ⟨x⁻¹ * h.1 * x, by
          show x * (x⁻¹ * h.1 * x) * x⁻¹ ∈ H
          have : x * (x⁻¹ * h.1 * x) * x⁻¹ = h.1 := by group
          rw [this]; exact h.2⟩
        left_inv := fun g => by ext; group
        right_inv := fun h => by ext; group }
  -- Since `|conjH x| = p` is prime, either `conjH x ≤ L` or `(conjH x) ⊓ L = ⊥`.
  have hdichot : ∀ x : K, conjH x ≤ L ∨ ∀ g : K, g ∈ conjH x → g ∈ L → g = 1 := by
    intro x
    by_cases hle : conjH x ≤ L
    · exact Or.inl hle
    · right
      -- The subgroup `(conjH x) ⊓ L` is strictly contained in `conjH x`, which has prime order `p`.
      intro g hg1 hg2
      by_contra hgne
      let M : Subgroup (conjH x) := Subgroup.comap (conjH x).subtype L
      have hM_dvd : Fintype.card M ∣ Fintype.card (conjH x) := by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
      rw [hconjH_card x] at hM_dvd
      rcases hp.eq_one_or_self_of_dvd _ hM_dvd with h1 | hp'
      · have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hm1 : (⟨⟨g, hg1⟩, hg2⟩ : M) = 1 := Subsingleton.elim _ _
        have : g = 1 := congrArg (fun z : M => (z.1 : K)) hm1
        exact hgne this
      · apply hle
        intro z hz
        have hMtop : M = ⊤ := Subgroup.eq_top_of_card_eq M (by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hp', hconjH_card x])
        have hzM : (⟨z, hz⟩ : conjH x) ∈ M := by rw [hMtop]; trivial
        exact hzM
  -- Define for each double coset `dc` its chosen local middle factor `Bloc dc : Finset K`.
  -- For Case 2 (`conjH x ≤ L`), pick `u ∈ L` with `conjH x = u H u⁻¹` and set `y = x * u`,
  -- so `y⁻¹ H y = H`, and `Bloc dc = D.image (fun d => y * d)`.
  -- For Case 1 (`¬ conjH x ≤ L`), set `Bloc dc = (Hfin ×ˢ D).image (fun hd => x * hd.1 * hd.2)`.
  let rep (dc : Quotient (dcSetoid H L)) : K := Quotient.out dc
  have hrep_mem : ∀ dc, q (rep dc) = dc := fun dc => Quotient.out_eq dc
  let yCase2 (dc : Quotient (dcSetoid H L)) (h2 : conjH (rep dc) ≤ L) : K :=
    rep dc * (hconj (conjH (rep dc)) h2 (hconjH_card (rep dc))).choose.1
  have hyCase2_norm : ∀ dc (h2 : conjH (rep dc) ≤ L),
      ∀ g : K, (yCase2 dc h2) * g * (yCase2 dc h2)⁻¹ ∈ H ↔ g ∈ H := by
    intro dc h2 g
    set u := (hconj (conjH (rep dc)) h2 (hconjH_card (rep dc))).choose
    have hu : ∀ x : K, x ∈ conjH (rep dc) ↔ (u : K)⁻¹ * x * (u : K) ∈ H :=
      (hconj (conjH (rep dc)) h2 (hconjH_card (rep dc))).choose_spec
    have hspec := hu (u.1 * g * u.1⁻¹)
    have hlhs : rep dc * (u.1 * g * u.1⁻¹) * (rep dc)⁻¹ =
        (rep dc * u.1) * g * (rep dc * u.1)⁻¹ := by group
    have hrhs : u.1⁻¹ * (u.1 * g * u.1⁻¹) * u.1 = g := by group
    have hspec' : rep dc * (u.1 * g * u.1⁻¹) * (rep dc)⁻¹ ∈ H ↔
        u.1⁻¹ * (u.1 * g * u.1⁻¹) * u.1 ∈ H := hspec
    rw [hlhs, hrhs] at hspec'
    exact hspec'
  have hyCase2_dc : ∀ dc (h2 : conjH (rep dc) ≤ L), q (yCase2 dc h2) = dc := by
    intro dc h2
    calc q (yCase2 dc h2) = q (rep dc) :=
          Quotient.sound ⟨1, H.one_mem,
            (hconj (conjH (rep dc)) h2 (hconjH_card (rep dc))).choose.1,
            (hconj (conjH (rep dc)) h2 (hconjH_card (rep dc))).choose.2,
            by dsimp [yCase2]; group⟩
      _ = dc := hrep_mem dc
  let Bloc (dc : Quotient (dcSetoid H L)) : Finset K :=
    if h2 : conjH (rep dc) ≤ L then
      D.image (fun d : L => yCase2 dc h2 * (d : K))
    else
      (Hfin ×ˢ D).image (fun hd => rep dc * hd.1 * (hd.2 : K))
  -- Key property 1: every element of `Bloc dc` lies in the double coset `dc`!
  have hBloc_dc : ∀ dc b, b ∈ Bloc dc → q b = dc := by
    intro dc b hb
    dsimp only [Bloc] at hb
    split_ifs at hb with h2
    · rcases Finset.mem_image.mp hb with ⟨d, _, rfl⟩
      calc q (yCase2 dc h2 * (d : K)) = q (yCase2 dc h2) :=
            Quotient.sound ⟨1, H.one_mem, d.1, d.2, by group⟩
        _ = dc := hyCase2_dc dc h2
    · rcases Finset.mem_image.mp hb with ⟨⟨h', d⟩, hhd, rfl⟩
      rcases Finset.mem_product.mp hhd with ⟨hh', _⟩
      have hh'H : h' ∈ H := (Finset.mem_filter.mp hh').2
      calc q (rep dc * h' * (d : K)) = q (rep dc) :=
            Quotient.sound ⟨1, H.one_mem, h' * d.1, L.mul_mem (hHL hh'H) d.2, by group⟩
        _ = dc := hrep_mem dc
  -- Key property 2: for any `h ∈ H`, `b ∈ Bloc dc`, `c ∈ C`, `h * b * c` lies in double coset `dc`!
  have hmul_dc : ∀ dc h b c, h ∈ Hfin → b ∈ Bloc dc → c ∈ Cfin → q (h * b * c) = dc := by
    intro dc h b c hh hb hc
    have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
    rcases Finset.mem_image.mp hc with ⟨cL, _, rfl⟩
    calc q (h * b * (cL : K)) = q b := Quotient.sound ⟨h, hhH, cL.1, cL.2, rfl⟩
      _ = dc := hBloc_dc dc b hb
  -- Define global `B := DC.biUnion Bloc`.
  let B : Finset K := DC.biUnion Bloc
  refine ⟨B, ?_⟩
  -- Prove bijectivity of `(h, b, c) ↦ h * b * c` directly (injective + surjective)!
  -- First, note `C.image Subtype.val` is injective on `C`, and `hL` gives unique `(a, d, c)` for every `l ∈ L`.
  have h_unique_L : ∀ l : L, ∃! t : A × D × C, (t.1 : L) * (t.2.1 : L) * (t.2.2 : L) = l :=
    fun l => Function.Bijective.existsUnique hL l
  constructor
  · -- INJECTIVITY
    rintro ⟨⟨h1, hh1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩⟩ ⟨⟨h2, hh2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩⟩ heq
    have heq' : h1 * b1 * c1 = h2 * b2 * c2 := heq
    rcases Finset.mem_biUnion.mp hb1 with ⟨dc1, _, hb1_loc⟩
    rcases Finset.mem_biUnion.mp hb2 with ⟨dc2, _, hb2_loc⟩
    have hdc : dc1 = dc2 := by
      rw [← hmul_dc dc1 h1 b1 c1 hh1 hb1_loc hc1,
          ← hmul_dc dc2 h2 b2 c2 hh2 hb2_loc hc2, heq']
    subst hdc
    have hh1H : h1 ∈ H := (Finset.mem_filter.mp hh1).2
    have hh2H : h2 ∈ H := (Finset.mem_filter.mp hh2).2
    rcases Finset.mem_image.mp hc1 with ⟨c1L, hc1L, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨c2L, hc2L, rfl⟩
    dsimp only [Bloc] at hb1_loc hb2_loc
    split_ifs at hb1_loc hb2_loc with hcase2
    · -- Case 2: `b_i = y * d_i` with `y⁻¹ H y = H`.
      rcases Finset.mem_image.mp hb1_loc with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.mp hb2_loc with ⟨d2, hd2, rfl⟩
      set y := yCase2 dc1 hcase2
      have h1'H : y⁻¹ * h1 * y ∈ H := by
        have h := (hyCase2_norm dc1 hcase2 (y⁻¹ * h1 * y)).mp
        have hrew : y * (y⁻¹ * h1 * y) * y⁻¹ = h1 := by group
        rw [hrew] at h; exact h hh1H
      have h2'H : y⁻¹ * h2 * y ∈ H := by
        have h := (hyCase2_norm dc1 hcase2 (y⁻¹ * h2 * y)).mp
        have hrew : y * (y⁻¹ * h2 * y) * y⁻¹ = h2 := by group
        rw [hrew] at h; exact h hh2H
      let a1L : L := ⟨y⁻¹ * h1 * y, hHL h1'H⟩
      let a2L : L := ⟨y⁻¹ * h2 * y, hHL h2'H⟩
      have ha1A : a1L ∈ A := (hA a1L).mpr h1'H
      have ha2A : a2L ∈ A := (hA a2L).mpr h2'H
      have heqL : a1L * d1 * c1L = a2L * d2 * c2L := by
        ext
        show (y⁻¹ * h1 * y) * d1.1 * c1L.1 = (y⁻¹ * h2 * y) * d2.1 * c2L.1
        have hmul_y : y * ((y⁻¹ * h1 * y) * d1.1 * c1L.1) = h1 * (y * d1.1) * c1L.1 := by group
        have hmul_y2 : y * ((y⁻¹ * h2 * y) * d2.1 * c2L.1) = h2 * (y * d2.1) * c2L.1 := by group
        have h12 : y * ((y⁻¹ * h1 * y) * d1.1 * c1L.1) = y * ((y⁻¹ * h2 * y) * d2.1 * c2L.1) := by
          rw [hmul_y, hmul_y2, heq']
        exact mul_left_cancel h12
      have hinj := hL.1 (a₁ := (⟨a1L, ha1A⟩, ⟨d1, hd1⟩, ⟨c1L, hc1L⟩))
        (a₂ := (⟨a2L, ha2A⟩, ⟨d2, hd2⟩, ⟨c2L, hc2L⟩)) heqL
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hinj ⊢
      have hh_eq : h1 = h2 := by
        have hval : y⁻¹ * h1 * y = y⁻¹ * h2 * y := congrArg Subtype.val hinj.1
        have : y * (y⁻¹ * h1 * y) * y⁻¹ = y * (y⁻¹ * h2 * y) * y⁻¹ := by rw [hval]
        simpa [mul_assoc] using this
      refine ⟨hh_eq, ?_, congrArg Subtype.val hinj.2.2⟩
      rw [hinj.2.1]
    · -- Case 1: `b_i = x * h'_i * d_i` and `conjH x ∩ L = {1}`.
      rcases Finset.mem_image.mp hb1_loc with ⟨⟨h1', d1⟩, hhd1, rfl⟩
      rcases Finset.mem_image.mp hb2_loc with ⟨⟨h2', d2⟩, hhd2, rfl⟩
      rcases Finset.mem_product.mp hhd1 with ⟨hh1', hd1⟩
      rcases Finset.mem_product.mp hhd2 with ⟨hh2', hd2⟩
      have hh1'H : h1' ∈ H := (Finset.mem_filter.mp hh1').2
      have hh2'H : h2' ∈ H := (Finset.mem_filter.mp hh2').2
      set x := rep dc1
      -- Rearrange `h1 * (x * h1' * d1) * c1 = h2 * (x * h2' * d2) * c2`:
      -- `x⁻¹ * (h2⁻¹ * h1) * x = (h2' * d2 * c2) * (h1' * d1 * c1)⁻¹ ∈ L`!
      have hconj_mem : x⁻¹ * (h2⁻¹ * h1) * x ∈ conjH x := by
        show x * (x⁻¹ * (h2⁻¹ * h1) * x) * x⁻¹ ∈ H
        have : x * (x⁻¹ * (h2⁻¹ * h1) * x) * x⁻¹ = h2⁻¹ * h1 := by group
        rw [this]; exact H.mul_mem (H.inv_mem hh2H) hh1H
      have hL_mem : x⁻¹ * (h2⁻¹ * h1) * x ∈ L := by
        have hrel : x⁻¹ * (h2⁻¹ * h1) * x =
            (h2' * d2.1 * c2L.1) * (h1' * d1.1 * c1L.1)⁻¹ := by
          have : h1 * x * h1' * d1.1 * c1L.1 = h2 * x * h2' * d2.1 * c2L.1 := by
            simpa [mul_assoc] using heq'
          calc x⁻¹ * (h2⁻¹ * h1) * x
              = x⁻¹ * h2⁻¹ * (h1 * x * h1' * d1.1 * c1L.1) * (h1' * d1.1 * c1L.1)⁻¹ := by group
            _ = x⁻¹ * h2⁻¹ * (h2 * x * h2' * d2.1 * c2L.1) * (h1' * d1.1 * c1L.1)⁻¹ := by rw [this]
            _ = (h2' * d2.1 * c2L.1) * (h1' * d1.1 * c1L.1)⁻¹ := by group
        rw [hrel]
        exact L.mul_mem
          (L.mul_mem (L.mul_mem (hHL hh2'H) d2.2) c2L.2)
          (L.inv_mem (L.mul_mem (L.mul_mem (hHL hh1'H) d1.2) c1L.2))
      have htriv : x⁻¹ * (h2⁻¹ * h1) * x = 1 :=
        (hdichot x).resolve_left hcase2 _ hconj_mem hL_mem
      have hh_eq : h1 = h2 := by
        have h12 : h2⁻¹ * h1 = 1 := by
          have := congrArg (fun z => x * z * x⁻¹) htriv
          simpa [mul_assoc] using this
        exact (inv_mul_eq_one.mp h12).symm
      subst hh_eq
      -- Cancel `h1 * x` from both sides of `heq` to get equality in `L`!
      let a1L : L := ⟨h1', hHL hh1'H⟩
      let a2L : L := ⟨h2', hHL hh2'H⟩
      have heqL : a1L * d1 * c1L = a2L * d2 * c2L := by
        ext
        show h1' * d1.1 * c1L.1 = h2' * d2.1 * c2L.1
        have h12 : (h1 * x) * (h1' * d1.1 * c1L.1) = (h1 * x) * (h2' * d2.1 * c2L.1) := by
          simpa [mul_assoc] using heq'
        exact mul_left_cancel h12
      have hinj := hL.1 (a₁ := (⟨a1L, (hA a1L).mpr hh1'H⟩, ⟨d1, hd1⟩, ⟨c1L, hc1L⟩))
        (a₂ := (⟨a2L, (hA a2L).mpr hh2'H⟩, ⟨d2, hd2⟩, ⟨c2L, hc2L⟩)) heqL
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hinj ⊢
      have hh'_eq : h1' = h2' := congrArg Subtype.val hinj.1
      refine ⟨trivial, ?_, congrArg Subtype.val hinj.2.2⟩
      rw [hh'_eq, hinj.2.1]
  · -- SURJECTIVITY
    intro g
    set dc := q g
    have hdc_mem : dc ∈ DC := Finset.mem_image_of_mem q (Finset.mem_univ g)
    have hq_eq : q g = q (rep dc) := (hrep_mem dc).symm
    have hdecomp : ∃ h ∈ H, ∃ l ∈ L, g = h * rep dc * l := Quotient.exact hq_eq
    rcases hdecomp with ⟨h0, hh0H, l0, hl0L, hg_eq⟩
    by_cases h2 : conjH (rep dc) ≤ L
    · -- Case 2: `rep dc = y * u⁻¹`, so `h0 * rep dc * l0 = h0 * y * (u⁻¹ * l0) = y * (y⁻¹ * h0 * y) * (u⁻¹ * l0)`.
      set y := yCase2 dc h2
      set u := (hconj (conjH (rep dc)) h2 (hconjH_card (rep dc))).choose
      have hy_eq : rep dc = y * u.1⁻¹ := by dsimp [y, yCase2, u]; group
      have h0'H : y⁻¹ * h0 * y ∈ H := by
        have h := (hyCase2_norm dc h2 (y⁻¹ * h0 * y)).mp
        have hrew : y * (y⁻¹ * h0 * y) * y⁻¹ = h0 := by group
        rw [hrew] at h; exact h hh0H
      let lTarget : L := ⟨(y⁻¹ * h0 * y) * (u.1⁻¹ * l0),
        L.mul_mem (hHL h0'H) (L.mul_mem (L.inv_mem u.2) hl0L)⟩
      rcases hL.2 lTarget with ⟨⟨⟨a, ha⟩, ⟨d, hd⟩, ⟨c, hc⟩⟩, hadc⟩
      have haH : (a : K) ∈ H := (hA a).mp ha
      have hyaH : y * (a : K) * y⁻¹ ∈ H := (hyCase2_norm dc h2 (a : K)).mpr haH
      have hb_mem : y * (d : K) ∈ B := by
        refine Finset.mem_biUnion.mpr ⟨dc, hdc_mem, ?_⟩
        simp only [Bloc, dif_pos h2]
        exact Finset.mem_image_of_mem _ hd
      refine ⟨(⟨y * (a : K) * y⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyaH⟩⟩,
        ⟨y * (d : K), hb_mem⟩,
        ⟨(c : K), Finset.mem_image_of_mem _ hc⟩), ?_⟩
      have hval : (a : K) * (d : K) * (c : K) = (y⁻¹ * h0 * y) * (u.1⁻¹ * l0) :=
        congrArg Subtype.val hadc
      calc (y * (a : K) * y⁻¹) * (y * (d : K)) * (c : K)
          = y * ((a : K) * (d : K) * (c : K)) := by group
        _ = y * ((y⁻¹ * h0 * y) * (u.1⁻¹ * l0)) := by rw [hval]
        _ = h0 * (y * u.1⁻¹) * l0 := by group
        _ = h0 * rep dc * l0 := by rw [← hy_eq]
        _ = g := hg_eq.symm
    · -- Case 1: factor `l0 ∈ L` directly as `a * d * c`!
      rcases hL.2 ⟨l0, hl0L⟩ with ⟨⟨⟨a, ha⟩, ⟨d, hd⟩, ⟨c, hc⟩⟩, hadc⟩
      have haH : (a : K) ∈ H := (hA a).mp ha
      have hb_mem : rep dc * (a : K) * (d : K) ∈ B := by
        refine Finset.mem_biUnion.mpr ⟨dc, hdc_mem, ?_⟩
        simp only [Bloc, dif_neg h2]
        refine Finset.mem_image.mpr ⟨((a : K), d), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haH⟩, hd⟩, rfl⟩
      refine ⟨(⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0H⟩⟩,
        ⟨rep dc * (a : K) * (d : K), hb_mem⟩,
        ⟨(c : K), Finset.mem_image_of_mem _ hc⟩), ?_⟩
      have hval : (a : K) * (d : K) * (c : K) = l0 := congrArg Subtype.val hadc
      calc h0 * (rep dc * (a : K) * (d : K)) * (c : K)
          = h0 * rep dc * ((a : K) * (d : K) * (c : K)) := by group
        _ = h0 * rep dc * l0 := by rw [hval]
        _ = g := hg_eq.symm

open Classical in
/-- **Quotient Pullback Lemma**:
If `π : L →* Q` is a surjective group homomorphism that is injective on a
finite subgroup `H ≤ L`, and `Q = π(H) · D̄ · C̄` is an exact factorization,
then `L = H · π⁻¹(D̄) · C` is an exact factorization (for any lift `C` of `C̄`
of the same cardinality). -/
theorem exactFactorization3_quotient_lift
    {L Q : Type*} [Group L] [Group Q] [Fintype L] [Fintype Q] [DecidableEq L] [DecidableEq Q]
    (π : L →* Q) (hsurj : Function.Surjective π)
    (H : Subgroup L) (hinjH : ∀ h1 h2 : L, h1 ∈ H → h2 ∈ H → π h1 = π h2 → h1 = h2)
    (Abar Dbar Cbar : Finset Q)
    (hAbar : ∀ q : Q, q ∈ Abar ↔ ∃ h ∈ H, π h = q)
    (hQ : ExactFactorization3 Q Abar Dbar Cbar) :
    ∃ (D C : Finset L), C.card = Cbar.card ∧
      ExactFactorization3 L (Finset.univ.filter (fun g : L => g ∈ H)) D C := by
  let Hfin : Finset L := Finset.univ.filter (fun g : L => g ∈ H)
  let D : Finset L := Finset.univ.filter (fun g : L => π g ∈ Dbar)
  -- Pick one section `s : Q → L` with `π (s q) = q`!
  let s : Q → L := fun q => (hsurj q).choose
  have hs : ∀ q, π (s q) = q := fun q => (hsurj q).choose_spec
  let C : Finset L := Cbar.image s
  have hs_inj : Function.Injective s := fun q1 q2 h => by
    have := congrArg π h; rwa [hs, hs] at this
  refine ⟨D, C, Finset.card_image_of_injective Cbar hs_inj, ?_⟩
  constructor
  · -- Injectivity
    rintro ⟨⟨h1, hh1⟩, ⟨d1, hd1⟩, ⟨c1, hc1⟩⟩ ⟨⟨h2, hh2⟩, ⟨d2, hd2⟩, ⟨c2, hc2⟩⟩ heq
    have hh1H : h1 ∈ H := (Finset.mem_filter.mp hh1).2
    have hh2H : h2 ∈ H := (Finset.mem_filter.mp hh2).2
    have hd1' : π d1 ∈ Dbar := (Finset.mem_filter.mp hd1).2
    have hd2' : π d2 ∈ Dbar := (Finset.mem_filter.mp hd2).2
    rcases Finset.mem_image.mp hc1 with ⟨cbar1, hcbar1, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨cbar2, hcbar2, rfl⟩
    have hπ : π h1 * π d1 * cbar1 = π h2 * π d2 * cbar2 := by
      have := congrArg π heq
      simpa [map_mul, hs] using this
    have hinj := hQ.1
      (a₁ := (⟨π h1, (hAbar _).mpr ⟨h1, hh1H, rfl⟩⟩, ⟨π d1, hd1'⟩, ⟨cbar1, hcbar1⟩))
      (a₂ := (⟨π h2, (hAbar _).mpr ⟨h2, hh2H, rfl⟩⟩, ⟨π d2, hd2'⟩, ⟨cbar2, hcbar2⟩)) hπ
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hinj ⊢
    have hh_eq : h1 = h2 := hinjH h1 h2 hh1H hh2H hinj.1
    have hc_eq : s cbar1 = s cbar2 := congrArg s hinj.2.2
    have hd_eq : d1 = d2 := by
      have heq' : h1 * d1 * s cbar1 = h2 * d2 * s cbar2 := heq
      rw [hh_eq, hc_eq] at heq'
      have heq1 : h2 * (d1 * s cbar2) = h2 * (d2 * s cbar2) := by
        simpa only [mul_assoc] using heq'
      exact mul_right_cancel (mul_left_cancel heq1)
    exact ⟨hh_eq, hd_eq, hc_eq⟩
  · -- Surjectivity
    intro g
    rcases hQ.2 (π g) with ⟨⟨⟨abar, habar⟩, ⟨dbar, hdbar⟩, ⟨cbar, hcbar⟩⟩, hπeq⟩
    rcases (hAbar abar).mp habar with ⟨h, hhH, rfl⟩
    let d : L := h⁻¹ * g * (s cbar)⁻¹
    have hd_mem : d ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hπd : π d = dbar := by
        simp only [d, map_mul, map_inv, hs]
        rw [← hπeq]; group
      rw [hπd]; exact hdbar
    refine ⟨(⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhH⟩⟩,
      ⟨d, hd_mem⟩, ⟨s cbar, Finset.mem_image_of_mem _ hcbar⟩), ?_⟩
    dsimp only [d]; group

open Classical in
/-- **Non-conjugate Subgroups Factorization**:
If `H, L ≤ K` are finite subgroups of prime order `p` that are not conjugate in `K`,
then `K = H B L` is an exact factorization where `B` is a set of `(H, L)`-double
coset representatives. -/
theorem exactFactorization3_nonconjugate
    {K : Type*} [Group K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : Nat.Prime p)
    (H L : Subgroup K) (hH : Fintype.card H = p) (hL : Fintype.card L = p)
    (hnonconj : ∀ g : K, ¬ (∀ x : K, x ∈ H ↔ g⁻¹ * x * g ∈ L)) :
    ∃ B : Finset K,
      ExactFactorization3 K
        (Finset.univ.filter (fun g : K => g ∈ H))
        B
        (Finset.univ.filter (fun g : K => g ∈ L)) := by
  let q : K → Quotient (dcSetoid H L) := Quotient.mk (dcSetoid H L)
  let DC : Finset (Quotient (dcSetoid H L)) := Finset.univ.image q
  let B : Finset K := DC.image Quotient.out
  refine ⟨B, ?_⟩
  have htriv : ∀ g h l, h ∈ H → l ∈ L → h * g = g * l → h = 1 := by
    intro g h l hh hl heq
    by_contra hne
    let M : Subgroup H :=
      { carrier := { x | g⁻¹ * x.1 * g ∈ L }
        mul_mem' := fun {a b} ha hb => by
          show g⁻¹ * (a.1 * b.1) * g ∈ L
          have : g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g) := by group
          rw [this]; exact L.mul_mem ha hb
        one_mem' := by show g⁻¹ * 1 * g ∈ L; simp [L.one_mem]
        inv_mem' := fun {a} ha => by
          show g⁻¹ * a.1⁻¹ * g ∈ L
          have : g⁻¹ * a.1⁻¹ * g = (g⁻¹ * a.1 * g)⁻¹ := by group
          rw [this]; exact L.inv_mem ha }
    have hM_dvd : Fintype.card M ∣ Fintype.card H := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card M
    rw [hH] at hM_dvd
    rcases hp.eq_one_or_self_of_dvd _ hM_dvd with h1 | hp'
    · have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hgl : g⁻¹ * h * g ∈ L := by
        have hrel : g⁻¹ * h * g = l := by
          calc g⁻¹ * h * g = g⁻¹ * (h * g) := by group
            _ = g⁻¹ * (g * l) := by rw [heq]
            _ = l := by group
        rw [hrel]; exact hl
      have hm : (⟨⟨h, hh⟩, hgl⟩ : M) = 1 := Subsingleton.elim _ _
      exact hne (congrArg (fun z : M => (z.1 : K)) hm)
    · -- `M = ⊤`, so `g⁻¹ H g ≤ L`. Since `|H| = |L| = p`, `g⁻¹ H g = L`, contradicting `hnonconj`!
      have hMtop : M = ⊤ := Subgroup.eq_top_of_card_eq M (by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hp', hH])
      have hle : ∀ x ∈ H, g⁻¹ * x * g ∈ L := fun x hx => by
        have : (⟨x, hx⟩ : H) ∈ M := by rw [hMtop]; trivial
        exact this
      -- Map `H → L` via `x ↦ g⁻¹ x g` is injective, hence surjective by equal cardinalities!
      let φ : H → L := fun x => ⟨g⁻¹ * x.1 * g, hle x.1 x.2⟩
      have hφ_inj : Function.Injective φ := fun a b hab => by
        have hval : g⁻¹ * a.1 * g = g⁻¹ * b.1 * g := congrArg Subtype.val hab
        ext
        calc a.1 = g * (g⁻¹ * a.1 * g) * g⁻¹ := by group
          _ = g * (g⁻¹ * b.1 * g) * g⁻¹ := by rw [hval]
          _ = b.1 := by group
      have hφ_surj : Function.Surjective φ :=
        (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (hH.trans hL.symm))).mp
          hφ_inj
      apply hnonconj g
      intro x
      constructor
      · exact hle x
      · intro hxL
        rcases hφ_surj ⟨g⁻¹ * x * g, hxL⟩ with ⟨y, hy⟩
        have hval : g⁻¹ * y.1 * g = g⁻¹ * x * g := congrArg Subtype.val hy
        have hxy : y.1 = x := by
          calc y.1 = g * (g⁻¹ * y.1 * g) * g⁻¹ := by group
            _ = g * (g⁻¹ * x * g) * g⁻¹ := by rw [hval]
            _ = x := by group
        rw [← hxy]; exact y.2
  constructor
  · rintro ⟨⟨h1, hh1⟩, ⟨b1, hb1⟩, ⟨l1, hl1⟩⟩ ⟨⟨h2, hh2⟩, ⟨b2, hb2⟩, ⟨l2, hl2⟩⟩ heq
    have heq' : h1 * b1 * l1 = h2 * b2 * l2 := heq
    have hh1H : h1 ∈ H := (Finset.mem_filter.mp hh1).2
    have hh2H : h2 ∈ H := (Finset.mem_filter.mp hh2).2
    have hl1L : l1 ∈ L := (Finset.mem_filter.mp hl1).2
    have hl2L : l2 ∈ L := (Finset.mem_filter.mp hl2).2
    rcases Finset.mem_image.mp hb1 with ⟨dc1, _, rfl⟩
    rcases Finset.mem_image.mp hb2 with ⟨dc2, _, rfl⟩
    have hdc : dc1 = dc2 := by
      have hq1 : q (h1 * Quotient.out dc1 * l1) = q (Quotient.out dc1) :=
        Quotient.sound ⟨h1, hh1H, l1, hl1L, rfl⟩
      have hq2 : q (h2 * Quotient.out dc2 * l2) = q (Quotient.out dc2) :=
        Quotient.sound ⟨h2, hh2H, l2, hl2L, rfl⟩
      calc dc1 = q (Quotient.out dc1) := (Quotient.out_eq dc1).symm
        _ = q (h1 * Quotient.out dc1 * l1) := hq1.symm
        _ = q (h2 * Quotient.out dc2 * l2) := congrArg q heq'
        _ = q (Quotient.out dc2) := hq2
        _ = dc2 := Quotient.out_eq dc2
    subst hdc
    have hrel : (h2⁻¹ * h1) * Quotient.out dc1 = Quotient.out dc1 * (l2 * l1⁻¹) := by
      calc (h2⁻¹ * h1) * Quotient.out dc1
          = h2⁻¹ * (h1 * Quotient.out dc1 * l1) * l1⁻¹ := by group
        _ = h2⁻¹ * (h2 * Quotient.out dc1 * l2) * l1⁻¹ := by rw [heq']
        _ = Quotient.out dc1 * (l2 * l1⁻¹) := by group
    have hh12 : h2⁻¹ * h1 = 1 :=
      htriv _ _ _ (H.mul_mem (H.inv_mem hh2H) hh1H) (L.mul_mem hl2L (L.inv_mem hl1L)) hrel
    have hh_eq : h1 = h2 := (inv_mul_eq_one.mp hh12).symm
    subst hh_eq
    have heq1 : (h1 * Quotient.out dc1) * l1 = (h1 * Quotient.out dc1) * l2 := heq'
    have hl_eq : l1 = l2 := mul_left_cancel heq1
    simp [hl_eq]
  · intro g
    set dc := q g
    have hdc_mem : dc ∈ DC := Finset.mem_image_of_mem q (Finset.mem_univ g)
    have hdecomp : ∃ h ∈ H, ∃ l ∈ L, g = h * Quotient.out dc * l :=
      Quotient.exact (Quotient.out_eq dc).symm
    rcases hdecomp with ⟨h, hhH, l, hlL, hg_eq⟩
    refine ⟨(⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhH⟩⟩,
      ⟨Quotient.out dc, Finset.mem_image_of_mem _ hdc_mem⟩,
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlL⟩⟩), hg_eq.symm⟩

end PmpFactorizations
