import Orient.Evo.Dyn.Convolution

/-! On the support of the mollifier every pair is strictly separated, so
the arbitrary extension of the plane correction is immaterial. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.Dyn
open Concrete

variable {a : Params} {R : ℕ} {z : Plane} {I : Cloud}

lemma kernel_support {r : ℝ} (p : 0 < r) {x : Plane} (h : kernel r x ≠ 0) : ‖x‖ < r := by
  have t : 0 < 1-‖x‖^2/r^2 := by
    by_contra d
    exact h (by rw [kernel,stepFn,ite_eq_right d])
  have q := (div_lt_one (by positivity : 0 < r^2)).mp (sub_pos.mp t)
  nlinarith [norm_nonneg x]

lemma dilated_sep (η : 0 < a.η) (hr : 0 < R) (s : separated none a.η I)
    {u : I → Plane} (m : densityAt a R u ≠ 0) (B : Cloud) :
    separated none a.η (perturbed R z Subtype.val B u) := by
  let r := a.η/(8*(R:ℝ)^6)
  have rp : 0 < r := by unfold r; positivity
  have d (i : I) : ‖u i‖ < r :=
    kernel_support rp fun h => m (Finset.prod_eq_zero (Finset.mem_univ i)
      (show kernel r (u i) / (∫ x, kernel r x) = 0 by rw [h,zero_div]))
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
  have p := s i.val i.property k.val k.property (fun t => ne (by rw [Subtype.ext t]))
  rw [sepDist] at p
  let b := 1+(1:ℝ)/(R:ℝ)^6
  have q : a.η+8*r < b * ‖i.val.1-k.val.1‖ := by
    have e : a.η+8*r = b*a.η := by unfold r b; field_simp
    rw [e]
    exact mul_lt_mul_of_pos_left p (by unfold b; positivity)
  simp only [sepDist,displace,add_sub_add_comm,sub_self,zero_add,← smul_sub,
    sub_sub_sub_cancel_right]
  let w := b • (i.val.1-k.val.1)
  have v := norm_sub_le (w+(u i-u k)) (u i-u k)
  rw [add_sub_cancel_right,show ‖w‖ = b*‖i.val.1-k.val.1‖ by
    rw [show w = b • _ from rfl,norm_smul,Real.norm_of_nonneg (by unfold b; positivity)]] at v
  change a.η < ‖w+(u i-u k)‖
  linarith [d i,d k,norm_sub_le (u i) (u k)]

lemma conv_clip (η : 0 < a.η) (hr : 0 < R) {C A : Cloud} (s : separated none a.η (C ∪ A))
    (U : Correction) (z : Plane) :
    convolve a U R z C A = convolve a (clipped a U) R z C A := by
  let J := C ∪ A
  change (∫ u : J → Plane, convAt a U R z Subtype.val J C u) =
    ∫ u : J → Plane, convAt a (clipped a U) R z Subtype.val J C u
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  by_cases m : densityAt a R u = 0
  · simp [convAt,m]
  have e (B : Cloud) :
      planeH a (clipped a U) (perturbed R z Subtype.val B u) =
      planeH a U (perturbed R z Subtype.val B u) := by
    rw [planeH,planeH,clipped,safe,ite_eq_left ⟨dilated_sep η hr s m _,by simp [inCell]⟩]
  rw [convAt,convAt,e,e]

def up (p : Period) (z : Plane) (A : Cloud) :=
  A.image fun x => (liftAt p z x.1,x.2)

lemma up_many {α : Type} [MeasurableSpace α] {X : α → Cloud} {z : α → Plane}
    (p : Period) (m : Measurable z) (h : Many X) : Many fun i => up p (z i) (X i) := by
  unfold up
  exact h.map fun _ _ _ mg _ mx => (liftAt_meas p (m.comp mg) mx.fst).prodMk mx.snd

lemma up_sep {C A : Cloud} {p : Period} (h : separated p a.η (C ∪ A)) {B : Cloud}
    (sub : B ⊆ up p z C) : separated none a.η (B ∪ up p z A) := by
  have e : B ∪ up p z A ⊆ up p z (C ∪ A) := by
    rw [up,up,Finset.image_union]
    exact Finset.union_subset_union sub (Finset.Subset.refl _)
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (e hx)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (e hy)
  exact (h i hi k hk (fun t => ne (by rw [t]))).trans_le (lifted_distance _ _ _ _)

lemma local_clip (η : 0 < a.η) {j : ℕ} (hr : 0 < a.R j)
    {C A : Cloud} {p : Period} (s : separated p a.η (C ∪ A))
    (U : ℕ → Correction) (V : Patch) (z : Plane) :
    localH a U j p (z,C,V) A = localH a (fun i => clipped a (U i)) j p (z,C,V) A := by
  unfold localH average
  exact Finset.sum_congr rfl fun B hB => congrArg (_ * ·)
    (conv_clip η hr (up_sep s (Finset.mem_powerset.mp hB)) _ _)

end Orient.Evo.Dyn
