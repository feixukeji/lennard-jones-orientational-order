import Orient.Swap.Perturb

/-! A common labelled parametrization for all subclouds inside (6.1). -/
noncomputable section
open Set LJ LJ.Local Orient.Concrete Filter Topology
open scoped Classical
namespace Orient.Swap

variable {n : ℕ} {a : Params} {b L t r : ℝ} {U : Correction}

def coords (a : Params) (U : Correction) (σ : Fin n → Bits) (x : Sector n) :=
  -a.β/2 * (∑ i, ∑ k, plainPair a.w (x i) (x k)) + sector none U σ x Finset.univ

lemma coords_eq (hη : 0 < a.η) {x : Sector n} (σ : Fin n → Bits)
    (sep : ∀ i k, i ≠ k → a.η < ‖x i-x k‖) :
    planeH a U (Finset.univ.image fun i => (x i,σ i)) = coords a U σ x := by
  have inj : Function.Injective (fun i => (x i,σ i)) := by
    intro i k h
    by_contra ne
    have t := sep i k ne
    rw [(Prod.mk.inj h).1,sub_self,norm_zero] at t
    exact hη.not_ge t.le
  rw [plane_eq,interaction]
  simp only [Finset.sum_image inj.injOn]
  rfl

lemma coords_continuous (sm : small a.η L b U) (hη : 0 < a.η)
    {x : Sector n} (σ : Fin n → Bits) (sep : ∀ i k, i ≠ k → a.η < ‖x i-x k‖) :
    ContinuousAt (coords a U σ) x := by
  unfold coords
  refine (continuousAt_const.mul ?_).add
    (sm.1.2.2 none (by simp) _ _ σ sep).continuousAt
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro k _
  change ContinuousAt (fun y : Sector n => plainPair a.w (y i) (y k)) x
  by_cases e : i = k
  · simp only [e,plainPair,sub_self]
    exact continuousAt_const
  have g := ((continuous_apply i).sub (continuous_apply k) :
    Continuous fun y : Sector n => y i-y k).norm.continuousAt (x := x)
  have d := (hη.trans (sep i k e)).ne'
  unfold plainPair Gen.V
  exact ((continuousAt_const.mul (g.rpow_const (.inl d))).sub
    (continuousAt_const.mul (g.rpow_const (.inl d)))).div_const _

def price (a : Params) (b N r t : ℝ) :=
  |-a.β/2| * (N*(N*(pairLip a.w a.η*t))) + N * (2*((t*r+a.η*t/8)*b))

lemma coords_change (sm : small a.η L b U) (hη : 0 < a.η) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (_hr : 0 ≤ r) {x : Sector n} (z : Plane) (σ : Fin n → Bits)
    (sep : ∀ i k, i ≠ k → a.η < ‖x i-x k‖)
    (near : ∀ i, ‖x i-z‖ ≤ r) (u : Sector n) (hu : ∀ i, ‖u i‖ ≤ a.η*t/8) :
    let v := fun i => t • (x i-z)+u i
    |coords a U σ (x+v) - coords a U σ x| ≤ price a b n r t := by
  intro v
  have hv (i) : ‖v i‖ ≤ t*r+a.η*t/8 := by
    exact (norm_add_le _ _).trans (add_le_add (by
      rw [norm_smul,Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (near i) ht) (hu i))
  have hs (s) (h : s ∈ Icc (0:ℝ) 1) (i k) (ne : i ≠ k) :
      a.η < ‖(x+s • v) i-(x+s • v) k‖ :=
    (sep i k ne).trans_le (segment_distance (z := z) hη ht (sep i k ne) (hu i) (hu k) h).1
  have cor := sector_change sm σ v hv hb hs
  have pp (i k) : |plainPair a.w ((x+v) i) ((x+v) k) - plainPair a.w (x i) (x k)| ≤
      pairLip a.w a.η*t := by
    by_cases e : i = k
    · simp only [e,plainPair,sub_self,abs_zero]
      exact mul_nonneg (pairLip_pos _ hη).le ht
    have h := segment_distance (z := z) hη ht (sep i k e) (hu i) (hu k)
      (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    simp only [one_smul] at h
    exact pair_change a.w hη (sep i k e).le ht h.1 h.2
  unfold coords price
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ cor)
  rw [abs_mul,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (n:ℝ)*(pairLip a.w a.η*t)) fun i _ => ?_).trans_eq (by simp))
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ => pp i k).trans_eq (by simp))

variable {I B : Cloud} {z : Plane}

lemma dilution (sm : small a.η L b U) (hη : 0 < a.η) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hs : separated none a.η I) (sub : B ⊆ I) {u : I → Plane} (hu : ∀ i, ‖u i‖ ≤ a.η*t/8) :
    ContinuousAt (fun w => planeH a U (dilate z t I w B)) u ∧
    (∀ r : ℝ, 0 ≤ r → (∀ i ∈ I, ‖i.1-z‖ ≤ r) →
      |planeH a U (dilate z t I u B) - planeH a U B| ≤ price a b B.card r t) := by
  let e := B.equivFin.symm
  let f := fun i => (e i).val
  let x := fun i => (f i).1
  let σ := fun i => (f i).2
  let idx := fun i => (⟨f i,sub (e i).property⟩ : I)
  let y := fun (w : I → Plane) i => x i + (t • (x i-z)+w (idx i))
  have sep (i k) (h : i ≠ k) : a.η < ‖x i-x k‖ :=
    hs _ (idx i).property _ (idx k).property (fun eq => h (e.injective (Subtype.ext eq)))
  have dest (i k) (h : i ≠ k) : a.η < ‖y u i-y u k‖ := by
    have e' := segment_distance (z := z) hη ht (sep i k h) (hu (idx i)) (hu (idx k))
      (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    simp only [one_smul] at e'
    exact (sep i k h).trans_le e'.1
  have src : Finset.univ.image (fun i => (x i,σ i)) = B := by
    ext w
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,h⟩ => h ▸ (e v).property,
      fun h => ⟨e.symm ⟨w,h⟩,Finset.mem_univ _,by simp [x,σ,f]⟩⟩
  have all (w : I → Plane) : dilate z t I w B =
      Finset.univ.image fun i => (y w i,σ i) := by
    have ee : Finset.univ.filter (fun i : I => i.val ∈ B) = Finset.univ.image idx := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      exact ⟨fun h => ⟨e.symm ⟨i.val,h⟩,Subtype.ext (by simp [idx,f])⟩,
        fun ⟨v,h⟩ => h ▸ (e v).property⟩
    rw [dilate,ee,Finset.image_image]
    refine Finset.image_congr fun i _ => Prod.ext ?_ rfl
    change z + (1+t) • (x i-z) + w (idx i) = y w i
    unfold y
    module
  constructor
  · have cy : Continuous y := by unfold y; fun_prop
    have event : ∀ᶠ w in 𝓝 u, ∀ i k, i ≠ k → a.η < ‖y w i-y w k‖ := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
      by_cases eq : i = k
      · exact .of_forall fun _ ne => (ne eq).elim
      have l : Continuous (fun w => ‖y w i-y w k‖) := by fun_prop
      exact (l.continuousAt.eventually (lt_mem_nhds (dest i k eq))).mono fun _ h _ => h
    refine ((coords_continuous sm hη σ dest).comp cy.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [event] with w hw
    rw [all]
    exact coords_eq hη σ hw
  intro r hr h
  have eq := coords_eq (U := U) hη σ sep
  rw [src] at eq
  rw [eq,all,coords_eq hη σ dest]
  exact coords_change sm hη hb ht hr z σ sep (fun i => h _ (idx i).property)
    (fun i => u (idx i)) (fun i => hu _)

end Orient.Swap
