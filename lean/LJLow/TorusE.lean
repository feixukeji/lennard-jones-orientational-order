import LJLow.Fund
import LJLow.Lower
import LJLow.StatementThermo

/-!
# The energy on a torus

Invariance of `torusEnergy`, its value for the crystal, and its description as the limit of the frozen energy of
large blocks.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LJ.Low

open LJ LowStatement

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (Γ : AddSubgroup Site)

include hn hm hℓ in
lemma summable_V_add (z : Plane) : Summable fun p : Site => pot m n (z + triPoint ℓ p) := by
  have h := ((Equiv.neg Site).summable_iff (f := fun p : Site => Gen.V m n ‖z - triPoint ℓ p‖)).mpr (summable_V hn hm hℓ z)
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, pot]
  rw [show triPoint ℓ (-p) = -triPoint ℓ p by
    have := triPoint_sub' ℓ 0 p; rwa [triPoint_zero', zero_sub, zero_sub] at this, sub_neg_eq_add]

include hn hm hℓ in
lemma summable_torus (z z' : Plane) : Summable fun p : Γ => pot m n (z - (z' + triPoint ℓ p.1)) := by
  refine ((summable_V hn hm hℓ (z - z')).subtype (Γ : Set Site)).congr fun p => ?_
  simp only [Function.comp_apply, pot, sub_add_eq_sub_sub]

lemma torus_comp {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (x : ι → Plane) :
    torusEnergy m n ℓ Γ (x ∘ e) = torusEnergy m n ℓ Γ x := by
  unfold torusEnergy
  congr 1
  exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl

/-- Invariance under translations of the particles by vectors of `Γ`. -/
lemma torus_shift {ι : Type*} [Fintype ι] (γ : ι → Γ) (x : ι → Plane) :
    torusEnergy m n ℓ Γ (fun i => x i + triPoint ℓ (γ i).1) = torusEnergy m n ℓ Γ x := by
  unfold torusEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← (Equiv.addLeft (γ i - γ j)).tsum_eq (fun p : Γ => pot m n (x i + triPoint ℓ (γ i).1 - (x j + triPoint ℓ (γ j).1 + triPoint ℓ p.1)))]
  refine tsum_congr fun p => ?_
  congr 1
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, AddSubgroup.coe_sub, triPoint_add', triPoint_sub']
  abel

include hn hm hℓ in
lemma measurable_torus {ι : Type} [Fintype ι] : Measurable fun x : ι → Plane => torusEnergy m n ℓ Γ x := by
  unfold torusEnergy
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  have h : Measurable fun z : Plane => ∑' p : Γ, pot m n (z - triPoint ℓ p.1) :=
    measurable_tsum_real (fun p => (measurable_V m n).comp (measurable_id.sub_const _).norm)
      fun z => (summable_V hn hm hℓ z).subtype (Γ : Set Site)
  have h1 := h.comp ((measurable_pi_apply (X := fun _ : ι => Plane) i).sub (measurable_pi_apply j))
  have h2 : (fun x : ι → Plane => ∑' p : Γ, pot m n (x i - (x j + triPoint ℓ p.1))) =
      (fun z : Plane => ∑' p : Γ, pot m n (z - triPoint ℓ p.1)) ∘ fun x : ι → Plane => x i - x j := by
    funext x
    simp only [Function.comp_apply, sub_add_eq_sub_sub]
  rw [h2]
  exact h1

/-! ### Representatives -/

variable {Γ} {S : Finset Site} (hS : Reps Γ S)

/-- Every site is `s + p` with `s ∈ S`, `p ∈ Γ`. -/
noncomputable def eS : S × Γ ≃ Site := Equiv.ofBijective (fun q => q.1.1 + q.2.1) (by
  constructor
  · rintro ⟨s, p⟩ ⟨t, q⟩ h
    have h0 : s.1 + p.1 = t.1 + q.1 := h
    obtain ⟨u, -, hu⟩ := hS (s.1 + p.1)
    have h1 := hu s.1 ⟨s.2, by rw [sub_add_cancel_left]; exact Γ.neg_mem p.2⟩
    have h2 := hu t.1 ⟨t.2, by rw [h0, sub_add_cancel_left]; exact Γ.neg_mem q.2⟩
    have h3 : s.1 = t.1 := h1.trans h2.symm
    refine Prod.ext (Subtype.ext h3) (Subtype.ext ?_)
    rw [h3] at h0
    exact add_left_cancel h0
  · intro p
    obtain ⟨s, ⟨hs, hsp⟩, -⟩ := hS p
    exact ⟨(⟨s, hs⟩, ⟨p - s, by have := Γ.neg_mem hsp; rwa [neg_sub] at this⟩), add_sub_cancel _ _⟩)

lemma eS_apply (s : S) (p : Γ) : eS hS (s, p) = s.1 + p.1 := rfl
/-- The representative of a site. -/
noncomputable def rp (q : Site) : S := ((eS hS).symm q).1

lemma rp_mem (s : S) : rp hS s.1 = s := by
  have : (eS hS).symm s.1 = (s, 0) := by rw [Equiv.symm_apply_eq, eS_apply]; simp
  unfold rp; rw [this]

lemma eS_symm_snd (q : Site) : ((eS hS).symm q).2.1 = q - (rp hS q).1 := by
  obtain ⟨⟨s, p⟩, rfl⟩ := (eS hS).surjective q
  unfold rp
  rw [Equiv.symm_apply_apply, eS_apply]
  exact (add_sub_cancel_left _ _).symm

lemma hasSum_fin_prod {α β : Type*} [Fintype α] {G : α × β → ℝ} {a : α → ℝ} (h : ∀ j, HasSum (fun p => G (j, p)) (a j)) :
    HasSum G (∑ j, a j) := by
  classical
  have h1 : ∀ j, HasSum (fun q : α × β => if q.1 = j then G q else 0) (a j) := fun j => by
    have hi : Function.Injective (fun p : β => (j, p)) := fun _ _ h => congrArg Prod.snd h
    refine (hi.hasSum_iff fun q hq => ?_).mp ((h j).congr_fun fun p => ?_)
    · exact ite_eq_right fun h => hq ⟨q.2, Prod.ext h.symm rfl⟩
    · simp
  have h2 := hasSum_sum (s := Finset.univ) fun j _ => h1 j
  simpa using h2

/-- Sums over `S × Γ` as sums over all sites. -/
lemma sum_reps {G : S → Γ → ℝ} (h : ∀ j, Summable (G j)) :
    HasSum (fun q : Site => G ((eS hS).symm q).1 ((eS hS).symm q).2) (∑ j, ∑' p, G j p) := by
  have h1 := hasSum_fin_prod (G := fun q : S × Γ => G q.1 q.2) fun j => (h j).hasSum
  exact ((eS hS).symm.hasSum_iff (f := fun q : S × Γ => G q.1 q.2)).mpr h1

include hn hm hℓ in
/-- The energy as a sum over all sites. -/
lemma torus_eq (x : S → Plane) : torusEnergy m n ℓ Γ x =
    1 / 2 * ∑ i, ∑' q : Site, pot m n (x i - (x (rp hS q) + triPoint ℓ (q - (rp hS q).1))) := by
  unfold torusEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (sum_reps hS fun j => summable_torus hn hm hℓ Γ (x i) (x j)).tsum_eq]
  refine tsum_congr fun q => ?_
  rw [eS_symm_snd]; rfl

include hn hm hℓ in
lemma summable_row (x : S → Plane) (i : S) :
    Summable fun q : Site => pot m n (x i - (x (rp hS q) + triPoint ℓ (q - (rp hS q).1))) := by
  refine (sum_reps hS fun j => summable_torus hn hm hℓ Γ (x i) (x j)).summable.congr fun q => ?_
  rw [eS_symm_snd]; rfl

include hn hm hℓ hS in
/-- The energy of the crystal. -/
lemma torus_sites : torusEnergy m n ℓ Γ (sites ℓ S) = Γ.index * Gen.latEnergy m n ℓ := by
  rw [torus_eq hn hm hℓ hS]
  have h1 : ∀ i : S, ∑' q : Site, pot m n (sites ℓ S i - (sites ℓ S (rp hS q) + triPoint ℓ (q - (rp hS q).1))) =
      siteSum m n ℓ := fun i => by
    have h2 : ∀ q : Site, pot m n (sites ℓ S i - (sites ℓ S (rp hS q) + triPoint ℓ (q - (rp hS q).1))) =
        Gen.V m n ‖triPoint ℓ (i.1 - q)‖ := fun q => by
      unfold pot sites
      rw [triPoint_sub', triPoint_sub']; congr 2; abel
    simp_rw [h2]
    rw [tsum_site_sub (fun z => Gen.V m n ‖triPoint ℓ z‖) i.1]
    have h3 := summable_V hn hm hℓ 0
    simp only [zero_sub, norm_neg] at h3
    rw [Local.tsum_split_zero h3, triPoint_zero', V_zero hn hm, zero_add]
    rfl
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_reps hS, nsmul_eq_mul]
  unfold Gen.latEnergy siteSum
  ring

end

end LJ.Low