import Orient.Swap.Str.Sobolev

/-! A variant of (metric): take differences after multiplication by χ.
The point term absorbs the product rule error. This also makes the
Sobolev estimate on each block apply directly to the weighted field. -/
noncomputable section
open LJ LJ.Local Orient.Concrete Set
open scoped Classical
namespace Orient.Swap.Str

variable {V : Finset Lattice} {h : ℝ}

def tip (e : Lattice × Fin 6) := e.1+eu e.2

def scale (a : Lattice → ℝ) (z : Patch) : Patch := fun i => a i • z i

structure Profile (V : Finset Lattice) (h : ℝ) where
  σ : Lattice → ℝ
  χ : Lattice → ℝ
  unit : ∀ i ∈ V, σ i^2+χ i^2 = 1
  pos : ∀ i ∈ V, 0 < χ i
  slow : ∀ e ∈ edges V, 4*h*|σ (tip e)-σ e.1| ≤ max (χ (tip e)) (χ e.1)
  lip : ∀ e ∈ edges V, h*|χ (tip e)-χ e.1| ≤ 1

def metric (p : Profile V h) (z : Patch) := mass₂ V z + h^2*gradient V (scale p.χ z)

lemma incidence (V : Finset Lattice) (z : Patch) :
    ∑ e ∈ edges V, (‖z (tip e)‖^2+‖z e.1‖^2) ≤ 12*mass₂ V z := by
  let f := fun e : Lattice × Fin 6 => ‖z e.1‖^2
  let all := V ×ˢ (Finset.univ : Finset (Fin 6))
  have g : ∑ e ∈ all, f e = 6*mass₂ V z := by
    simp [all,f,Finset.sum_product,mass₂,Finset.mul_sum]
  have l : ∑ e ∈ edges V, ‖z (tip e)‖^2 ≤ ∑ e ∈ all, f e := by
    refine Finset.sum_le_sum_of_injOn (fun e => (tip e,e.2)) ?_ ?_
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    · rintro ⟨i,m⟩ _ ⟨j,n⟩ _ e
      simp only [tip,Prod.mk.injEq] at e
      obtain ⟨e,rfl⟩ := e
      rw [add_right_cancel e]
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2,Finset.mem_univ _⟩
  have r : ∑ e ∈ edges V, ‖z e.1‖^2 ≤ ∑ e ∈ all, f e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_add_distrib]
  linarith only [l,r,g]

private lemma contract_edge (hh : 0 < h) {s t a : ℝ}
    (_ha : 0 < a) (e : s^2+a^2 = 1) (le : 4*h*|s-t| ≤ a) (x y : Plane) :
    h^2*‖s • x-t • y‖^2 ≤ h^2*‖x-y‖^2 + ‖y‖^2/16 := by
  have b : h*‖s • x-t • y‖ ≤ |s| * (h*‖x-y‖) + a*(‖y‖/4) := by
    have d := norm_add_le (s • (x-y)) ((s-t) • y)
    rw [show s • (x-y)+(s-t) • y = s • x-t • y by rw [smul_sub,sub_smul]; abel,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at d
    linarith only [mul_le_mul_of_nonneg_left d hh.le,mul_le_mul_of_nonneg_right le (norm_nonneg y)]
  rw [← mul_pow,← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) b 2).trans ?_
  have f : |s|^2 + a^2 = 1 := by rwa [sq_abs]
  linarith only [congrArg (((h*‖x-y‖)^2+(‖y‖/4)^2) * ·) f,
    sq_nonneg (a*(h*‖x-y‖)-|s| * (‖y‖/4))]

lemma contract_pair (hh : 0 < h) (p : Profile V h) (z : Patch)
    (e : Lattice × Fin 6) (he : e ∈ edges V) :
    h^2*‖p.σ (tip e) • z (tip e)-p.σ e.1 • z e.1‖^2 ≤
      h^2*‖z (tip e)-z e.1‖^2 + (‖z (tip e)‖^2+‖z e.1‖^2)/16 := by
  obtain ⟨g,a⟩ := Finset.mem_filter.mp he
  have b := (Finset.mem_product.mp g).1
  have d := p.slow e he
  rcases le_total (p.χ e.1) (p.χ (tip e)) with l|l
  · rw [max_eq_left l] at d
    exact (contract_edge hh (p.pos _ a) (p.unit _ a) d _ _).trans
      (by linarith [sq_nonneg ‖z (tip e)‖])
  rw [max_eq_right l,abs_sub_comm] at d
  rw [norm_sub_rev,norm_sub_rev (z (tip e))]
  exact (contract_edge hh (p.pos _ b) (p.unit _ b) d _ _).trans
    (by linarith [sq_nonneg ‖z e.1‖])

lemma contract (hh : 0 < h) (p : Profile V h) (z : Patch) (nz : ∃ i ∈ V, z i ≠ 0) :
    metric p (scale p.σ z) < metric p z := by
  let y := scale p.χ z
  have e : scale p.χ (scale p.σ z) = scale p.σ y := by
    ext1 i
    exact smul_comm _ _ _
  have r : mass₂ V (scale p.σ z) + mass₂ V y = mass₂ V z := by
    rw [mass₂,mass₂,mass₂,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [y,scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [← add_mul,p.unit i hi,one_mul]
  have l : 0 < mass₂ V y := by
    obtain ⟨i,hi,a⟩ := nz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,hi,sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (p.pos i hi).ne' a))⟩
  have g := Finset.sum_le_sum (contract_pair hh p y)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at g
  have u : h^2*gradient V (scale p.σ y) ≤
      h^2*gradient V y+(∑ e ∈ edges V, (‖y (tip e)‖^2+‖y e.1‖^2))/16 := by
    rw [Finset.sum_add_distrib]
    exact g
  rw [metric,e,metric]
  change _ < mass₂ V z + h^2*gradient V y
  linarith only [u,r,l,incidence V y]

private lemma diff_scaled (hh : 0 < h) (p : Profile V h) (z : Patch)
    (e : Lattice × Fin 6) (he : e ∈ edges V) :
    h^2*‖scale p.χ z (tip e)-scale p.χ z e.1‖^2 ≤
      2*h^2*‖z (tip e)-z e.1‖^2 + 2*(‖z (tip e)‖^2+‖z e.1‖^2) := by
  have m : tip e ∈ V := (Finset.mem_filter.mp he).2
  have a : p.χ (tip e) ≤ 1 := by nlinarith [p.unit _ m,sq_nonneg (p.σ (tip e))]
  have d := norm_add_le (p.χ (tip e) • (z (tip e)-z e.1)) ((p.χ (tip e)-p.χ e.1) • z e.1)
  rw [show p.χ (tip e) • (z (tip e)-z e.1)+(p.χ (tip e)-p.χ e.1) • z e.1 =
    scale p.χ z (tip e)-scale p.χ z e.1 by unfold scale;rw [smul_sub,sub_smul];abel,
    norm_smul,norm_smul,Real.norm_of_nonneg (p.pos _ m).le,Real.norm_eq_abs] at d
  have g : h*‖scale p.χ z (tip e)-scale p.χ z e.1‖ ≤ h*‖z (tip e)-z e.1‖+‖z e.1‖ := by
    linarith only [mul_le_mul_of_nonneg_left d hh.le,
      mul_le_mul_of_nonneg_right a (show 0 ≤ h*‖z (tip e)-z e.1‖ by positivity),
      mul_le_mul_of_nonneg_right (p.lip e he) (norm_nonneg (z e.1))]
  linarith only [pow_le_pow_left₀ (by positivity) g 2,
    sq_nonneg (h*‖z (tip e)-z e.1‖-‖z e.1‖),sq_nonneg ‖z (tip e)‖]

theorem metric_bound (hh : 0 < h) (p : Profile V h) (z : Patch) :
    metric p z ≤ 25*mass₂ V z + 2*h^2*gradient V z := by
  have g := Finset.sum_le_sum (diff_scaled hh p z)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at g
  have e := incidence V z
  rw [Finset.sum_add_distrib] at e
  unfold metric gradient
  unfold tip at e g
  linarith only [e,g]

lemma normForm_weighted (p : Profile V h) (z : Patch) :
    normForm h V (scale p.χ z) ≤ metric p z := by
  apply add_le_add_left
  refine Finset.sum_le_sum fun i hi => ?_
  rw [scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (by linarith [p.unit i hi,sq_nonneg (p.σ i)])

theorem metric_wall (hh : 0 < h) {I J : Finset ℤ} (a : Block h I) (b : Block h J)
    (p : Profile (I ×ˢ J) h) (W : Lattice → ℝ) (z : Patch) {A : ℝ} (ha : 0 ≤ A)
    (moment : 16*(∑ v ∈ I ×ˢ J, W v^4) ≤ h^2*A^4) :
    ∑ v ∈ I ×ˢ J, W v*p.χ v*‖z v‖^2 ≤ A*metric p z := by
  refine wall_holder hh a b W _ z ha ?_ (normForm_weighted p z) moment
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Orient.Swap.Str
