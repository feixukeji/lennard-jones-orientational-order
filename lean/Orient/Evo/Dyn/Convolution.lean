import Orient.Evo.Dyn.Regular

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical
namespace Orient.Evo.Dyn
open Concrete

abbrev Particle := Plane × Bits

def displace (R : ℕ) (z : Plane) (x : Particle) (u : Plane) : Particle :=
  (z + (1+(1:ℝ)/(R:ℝ)^6) • (x.1-z) + u,x.2)

def perturbed {ι : Type} [Fintype ι] (R : ℕ) (z : Plane)
    (x : ι → Particle) (B : Cloud) (u : ι → Plane) :=
  (Finset.univ.filter fun i => x i ∈ B).image fun i => displace R z (x i) (u i)

def densityAt {ι : Type} [Fintype ι] (a : Params) (R : ℕ) (u : ι → Plane) :=
  let r := a.η/(8*(R:ℝ)^6)
  ∏ i, kernel r (u i) / (∫ x, kernel r x)

def convAt {ι : Type} [Fintype ι] (a : Params) (U : Correction) (R : ℕ)
    (z : Plane) (x : ι → Particle) (I C : Cloud) (u : ι → Plane) :=
  densityAt a R u * (planeH a U (perturbed R z x I u) - planeH a U (perturbed R z x C u))

lemma conv_eq (a : Params) (U : Correction) (R : ℕ) (z : Plane) (C A : Cloud)
    {n : ℕ} {x : Fin n → Particle} (hx : Function.Injective x)
    (eq : C ∪ A = Finset.univ.image x) :
    convolve a U R z C A = ∫ u, convAt a U R z x (C ∪ A) C u := by
  let I := C ∪ A
  have m (i) : x i ∈ I := by rw [show I = _ from eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let e : Fin n ≃ I := Equiv.ofBijective (fun i => ⟨x i,m i⟩)
    ⟨fun _ _ h => hx (congrArg Subtype.val h),by
      rintro ⟨y,hy⟩
      rw [show I = _ from eq] at hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i,rfl⟩⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => Plane) e
  have t := (volume_measurePreserving_piCongrLeft (fun _ : I => Plane) e).integral_comp
    E.measurableEmbedding (convAt a U R z Subtype.val I C)
  refine t.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
  have eu (i) : E u (e i) = u i := Equiv.piCongrLeft_apply_apply (P := fun _ : I => Plane) e u i
  have p (B) : perturbed R z Subtype.val B (E u) = perturbed R z x B u := by
    ext v
    simp only [perturbed,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [eu] at h
      exact ⟨i,hj,h⟩
    rintro ⟨i,hi,h⟩
    exact ⟨e i,hi,by rw [eu]; exact h⟩
  have d : densityAt a R (E u) = densityAt a R u := by
    unfold densityAt
    dsimp only
    rw [← Equiv.prod_comp e]
    simp only [eu]
  change convAt a U R z Subtype.val I C (E u) = _
  rw [convAt,d,p,p]
  rfl

variable {α : Type} [MeasurableSpace α] {n : ℕ} {C A : α → Cloud}
  {z : α → Plane} {x : Fin n → α → Particle} {U : Correction} {L : ℝ} {a : Params}

lemma perturbed_many (R : ℕ) (mz : Measurable z) (m : ∀ i, Measurable (x i)) (b : Many C)
    {u : α → Fin n → Plane} (mu : Measurable u) :
    Many fun t => perturbed R (z t) (fun i => x i t) (C t) (u t) := by
  have t : Many fun a => Finset.univ.filter (fun i => x i a ∈ C a) := by
    apply (Many.const Finset.univ).filter
    intro δ _ g mg i mi
    exact (b.comp mg).list.item _ (cases_countable (f := fun a j => x j (g a)) mi
      fun j => (m j).comp mg)
  apply t.map
  intro δ _ g mg i mi
  apply cases_countable (f := fun a k => displace R (z (g a)) (x k (g a)) (u (g a) k)) mi
  intro k
  unfold displace
  fun_prop

lemma kernel_meas (r : ℝ) : Measurable (kernel r) := by
  have t : Measurable stepFn := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const
  exact t.comp (show Measurable (fun x : Plane => 1-‖x‖^2/r^2) by fun_prop)

def clipped (a : Params) (U : Correction) : Correction := fun q => safe q a.η U

lemma convolve_meas (h : Regular a.η L U) (R : ℕ) (mz : Measurable z)
    (c : Many C) (d : Many A) :
    Measurable fun t => convolve a (clipped a U) R (z t) (C t) (A t) := by
  apply (c.union d).enumerate
  intro D n x mx inj eq
  have e (t : D) := conv_eq a (clipped a U) R (z t.val) (C t.val) (A t.val) (inj t) (eq t)
  simp only [e]
  let F := fun y : D × (Fin n → Plane) => convAt a (clipped a U) R (z y.1.val)
    (fun i => x i y.1) (C y.1.val ∪ A y.1.val) (C y.1.val) y.2
  have m : Measurable F := by
    have v : Measurable (fun y : D × (Fin n → Plane) => y.1.val) :=
      measurable_subtype_coe.comp measurable_fst
    have p (B : α → Cloud) (hb : Many B) := perturbed_many R (mz.comp v)
      (x := fun i (y : D × (Fin n → Plane)) => x i y.1)
      (fun i => (mx i).comp measurable_fst) (hb.comp v) measurable_snd
    have dm : Measurable fun y : D × (Fin n → Plane) => densityAt a R y.2 := by
      unfold densityAt
      dsimp only
      exact Finset.measurable_fun_prod _ fun i _ =>
        ((kernel_meas _).comp ((measurable_pi_apply i).comp measurable_snd)).div_const _
    exact dm.mul ((safe_plane a h (p _ (c.union d))).sub (safe_plane a h (p _ c)))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

end Orient.Evo.Dyn
