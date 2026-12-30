import Order.AnnulusPairs
import Order.StripBuffer

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

private def ringSteps (R : ℕ) (x : Lattice) :=
  if hx : x ∈ Ring R then
    (univ.erase (⟨x,hx⟩ : Ring R)).image fun y => y.val-x
  else ∅

private lemma ringSteps_mem {R : ℕ} {x v : Lattice} :
    v ∈ ringSteps R x ↔ x ∈ Ring R ∧ x+v ∈ Ring R ∧ v ≠ 0 := by
  by_cases hx : x ∈ Ring R
  · rw [ringSteps,dite_eq_left hx,mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [add_sub_cancel]
      exact ⟨hx,y.property,sub_ne_zero.mpr fun e => (mem_erase.mp hy).1 (Subtype.ext e)⟩
    rintro ⟨_,hy,hv⟩
    refine ⟨⟨x+v,hy⟩,mem_erase.mpr ⟨?_,mem_univ _⟩,add_sub_cancel_left ..⟩
    intro eq
    have e : x+v = x := congrArg Subtype.val eq
    exact hv (add_left_cancel (e.trans (add_zero x).symm))
  simp [ringSteps,hx]

private lemma ringSteps_sum {R : ℕ} (f : Vib.Sites (100*R) → Lattice → ℝ)
    (g : Ring R → Ring R → ℝ)
    (step : ∀ i, ∀ hi : siteLabel i ∈ Ring R, ∀ y : Ring R,
      f i (y.val-siteLabel i) = g ⟨siteLabel i,hi⟩ y) :
    (∑ i, ∑ v ∈ ringSteps R (siteLabel i), f i v) =
      ∑ x : Ring R, ∑ y ∈ univ.erase x, g x y := by
  let D := univ.filter fun i : Vib.Sites (100*R) => siteLabel i ∈ Ring R
  have off (i) (hi : i ∈ univ) (out : i ∉ D) : ∑ v ∈ ringSteps R (siteLabel i), f i v = 0 := by
    have miss : siteLabel i ∉ Ring R := fun h => out (mem_filter.mpr ⟨hi,h⟩)
    simp [ringSteps,miss]
  rw [← sum_subset (filter_subset _ _) off]
  refine sum_bij (fun i hi => (⟨siteLabel i,(mem_filter.mp hi).2⟩ : Ring R))
    (fun _ _ => mem_univ _) (fun _ _ _ _ e => label_injective _ (congrArg Subtype.val e)) ?_ ?_
  · intro x _
    have mem : x.val ∈ Concrete.square (100*R) := (mem_filter.mp x.property).1
    rw [← labels_square] at mem
    obtain ⟨i,hi,e⟩ := mem_image.mp mem
    exact ⟨i,mem_filter.mpr ⟨hi,e.symm ▸ x.property⟩,Subtype.ext e⟩
  intro i hi
  have hx := (mem_filter.mp hi).2
  rw [ringSteps,dite_eq_left hx,sum_image (fun _ _ _ _ e => Subtype.ext (sub_left_inj.mp e))]
  exact sum_congr rfl fun y _ => step i hx y

theorem active_pairs {a : Params} {l A c : ℝ} {R n : ℕ} {both : Bool}
    (m : Vib.Margin a l) (h : 0 < R) (large : 4*A ≤ R)
    (hw : 0 < width R (n+1))
    (law : ∀ I : Vib.Sites (100*R) → Finset Lattice, (∀ i, 0 ∉ I i) →
      (∀ i, offsets A ⊆ I i) → ∀ u b : Field (100*R),
        c*Vib.Mod.edges b ≤ Vib.Mod.D₂ (Vib.Mod.directed a l I) u b b)
    (X V : Ring R → Plane)
    (fixed : ∀ i : Ring R, |sigma (coord R (n+1) both i)| = 1 → V i = 0) :
    c*Vib.Mod.edges (Run.periodField (100*R) (extendByZero (Ring R) V)) ≤
      Hess (ringPairs a l (Ring R)) X V V := by
  have hm : 0 < 100*R := by positivity
  let P (Y : Ring R → Plane) := Run.periodField (100*R) (extendByZero (Ring R) Y)
  let I (i : Vib.Sites (100*R)) := offsets A ∪ ringSteps R (siteLabel i)
  have nz (i) : 0 ∉ I i := by
    intro mem
    rcases mem_union.mp mem with hv|hv
    · exact (Vib.offsets_iff _ _ |>.mp hv).1 rfl
    exact (ringSteps_mem.mp hv).2.2 rfl
  let f (i : Vib.Sites (100*R)) (v : Lattice) :=
    Vib.Mod.D₂ (pair a (triPoint l v)) (Vib.relative i (P X) v)
      (Vib.relative i (P V) v) (Vib.relative i (P V) v)
  have trim (i) : (∑ v ∈ I i, f i v) = ∑ v ∈ ringSteps R (siteLabel i), f i v := by
    symm
    refine sum_subset subset_union_right fun v hv out => ?_
    obtain ⟨ne,near⟩ := (Vib.offsets_iff v A).mp ((mem_union.mp hv).resolve_right out)
    have zero : Vib.relative i (P V) v = 0 := by
      by_contra active
      obtain ⟨left,right⟩ := short_active h large hw V fixed i v near active
      exact out (ringSteps_mem.mpr ⟨left,right,ne⟩)
    simp only [f,zero,map_zero]
  have delta (Y : Ring R → Plane) (i : Vib.Sites (100*R)) (hi : siteLabel i ∈ Ring R)
      (y : Ring R) :
      Vib.relative i (P Y) (y.val-siteLabel i) = Y y-Y ⟨siteLabel i,hi⟩ := by
    have mem : siteLabel i + (y.val-siteLabel i) ∈ Concrete.square (100*R) := by
      rw [add_sub_cancel]
      exact (mem_filter.mp y.property).1
    have eq := period_label hm mem
    rw [add_sub_cancel] at eq
    rw [Vib.relative,Vib.FinVol.reindex hm]
    change extendByZero (Ring R) Y (siteLabel (Vib.FinVol.translation hm (y.val-siteLabel i) i)) -
      extendByZero (Ring R) Y (siteLabel i) = _
    simp [eq,extendByZero,hi,y.property]
  refine (law I nz (fun _ => subset_union_left) (P X) (P V)).trans_eq ?_
  rw [Vib.Mod.directed_hessian m nz,ring_hessian m,← sum_div]
  change (∑ i, ∑ v ∈ I i, f i v)/2 = _
  simp_rw [trim]
  refine congrArg (· / (2:ℝ)) (ringSteps_sum f (fun x y : Ring R =>
    Vib.Mod.D₂ (pair a (triPoint l (y.val-x.val))) (X y-X x) (V y-V x) (V y-V x)) ?_)
  intro i hi y
  simp only [f,delta X i hi y,delta V i hi y]

end Orient.Swap.Str
