import Orient.Swap.Mass

/-! The winding-number definition cannot select a point outside a
closed ball containing every vertex. The polygon need not be convex. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical ComplexConjugate
namespace Orient.Swap

lemma boundary_iff {n : ℕ} {v : Lattice} :
    v ∈ Concrete.boundary n ↔ rad v = n := by
  rw [Concrete.boundary,Finset.mem_filter,Concrete.box,Finset.mem_product,
    Finset.mem_Icc,Finset.mem_Icc,rad]
  omega

private def prev (n : ℕ) (w : Lattice) : Lattice :=
  if w.2 = -(n:ℤ) ∧ -(n:ℤ) < w.1 then w-(1,0)
  else if w.1 = n ∧ -(n:ℤ) < w.2 then w-(0,1)
  else if w.2 = n ∧ w.1 < n then w+(1,0) else w+(0,1)

lemma next_step {n : ℕ} (hn : 0 < n) {v : Lattice} (hv : v ∈ Concrete.boundary n) :
    Concrete.next v ∈ Concrete.boundary n ∧ prev n (Concrete.next v) = v := by
  have h := boundary_iff.mp hv
  rw [boundary_iff,Concrete.next]
  simp only [h]
  unfold rad at h
  split_ifs <;> simp only [rad,prev,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    split_ifs <;> simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    omega

lemma boundary_sum {n : ℕ} (hn : 0 < n) (f : Lattice → ℝ) :
    ∑ v ∈ Concrete.boundary n, (f (Concrete.next v) - f v) = 0 := by
  have inj : InjOn Concrete.next ↑(Concrete.boundary n) := fun _ hv _ hw e =>
    (next_step hn hv).2.symm.trans ((congrArg (prev n) e).trans (next_step hn hw).2)
  have eq : (Concrete.boundary n).image Concrete.next = Concrete.boundary n := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injOn inj).ge
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (next_step hn hw).1
  rw [Finset.sum_sub_distrib,← Finset.sum_image inj,eq,sub_self]

def phase (u v : Plane) : ℂ := ⟨u 0*v 0+u 1*v 1,Local.cross u v⟩

private lemma norm_sq (u : Plane) : ‖u‖^2 = u 0^2 + u 1^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,sq_abs]

private lemma phase_pos {x z u : Plane} (h : ‖u-z‖ < ‖x-z‖) :
    0 < (phase (z-x) (u-x)).re := by
  have p := sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr h
  rw [norm_sq,norm_sq] at p
  simp only [phase,PiLp.sub_apply] at p ⊢
  nlinarith [sq_nonneg (u 0-x 0),sq_nonneg (u 1-x 1)]

lemma phase_diff {u v w : Plane} (hw : 0 < ‖w‖)
    (hu : 0 < (phase w u).re) (hv : 0 < (phase w v).re) :
    (phase u v).arg = (phase w v).arg - (phase w u).arg := by
  have eq : phase w v * conj (phase w u) = ((‖w‖^2:ℝ):ℂ) * phase u v := by
    rw [norm_sq]
    apply Complex.ext <;> simp [phase,Local.cross,pow_two] <;> ring
  have ne : phase w u ≠ 0 := fun e => by simp [e] at hu
  have nf : phase w v ≠ 0 := fun e => by simp [e] at hv
  have e := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hu))
  have f := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hv))
  have c : (conj (phase w u)).arg = -(phase w u).arg := by
    rw [Complex.arg_conj,ite_eq_right (by linarith [Real.pi_pos])]
  rw [← Complex.arg_real_mul (phase u v) (pow_pos hw 2),← eq,
    Complex.arg_mul nf (by simpa using ne) (by rw [c]; constructor <;> linarith),
    c,sub_eq_add_neg]

lemma inside_radius {n : ℕ} (hn : 0 < n) {Y : Patch} {x z : Plane} {r : ℝ}
    (hin : inside n Y x) (h : ∀ v ∈ Concrete.boundary n, ‖Y v-z‖ ≤ r) : ‖x-z‖ ≤ r := by
  by_contra! out
  have pos (v) (hv : v ∈ Concrete.boundary n) :=
    phase_pos ((h v hv).trans_lt out)
  have hw : 0 < ‖z-x‖ := by
    have hv : ((n:ℤ),0) ∈ Concrete.boundary n := boundary_iff.mpr (by simp [rad])
    rw [norm_sub_rev]
    exact (norm_nonneg _).trans_lt ((h _ hv).trans_lt out)
  let f := fun v => (phase (z-x) (Y v-x)).arg
  have e : ∑ v ∈ Concrete.boundary n, (phase (Y v-x) (Y (Concrete.next v)-x)).arg = 0 :=
    (Finset.sum_congr rfl fun v hv => phase_diff hw (pos v hv)
      (pos _ (next_step hn hv).1)).trans (boundary_sum hn f)
  exact Real.pi_pos.not_ge (hin.2.le.trans_eq e)

lemma cap_support {b x : ℝ} (hb : 0 < b) (h : cap b x ≠ 0) : x ≤ 2*b := by
  by_contra! e
  exact h (step_zero (div_nonpos_of_nonpos_of_nonneg (by linarith : 2*b-x ≤ 0)
    (by linarith : 0 ≤ 2*b-b)))

lemma polygon_radius {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
    (hR : 0 < a.R j) (hk : 0 < K₀ a) (old : ∃ A, 0 < old a l j p ν A) :
    ∀ x ∈ polygon a j p ν, ‖liftAt p ν.1 x-ν.1‖ ≤ 2*K₀ a*a.R j := by
  obtain ⟨A,hA⟩ := old
  intro x hx
  refine inside_radius (by omega : 0 < 5*a.R j) hx.2 ?_
  intro v hv
  have e := boundary_iff.mp hv
  have hband : v ∈ band a j := ⟨e.ge,by omega⟩
  have mem : v ∈ (patch (a.R j) true).filter (· ∈ band a j) := by
    refine Finset.mem_filter.mpr ⟨?_,hband⟩
    simp only [patch,Concrete.box,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
      ↓reduceIte,rad] at e ⊢
    omega
  rw [mul_assoc]
  apply cap_support (by positivity)
  intro zero
  have w : weight a l j p ν A true = 0 := by
    unfold weight
    dsimp only
    refine (congrArg (max (0:ℝ)) ((tsum_congr ?_).trans tsum_zero)).trans (max_self _)
    intro X
    have q := X.property.2.2.2.2.2.1 v hband
    have off : cap (K₀ a*a.R j) ‖X.val v-ν.1‖ = 0 := by rw [q]; exact zero
    rw [Finset.prod_eq_zero mem off,zero_mul,zero_mul]
  simp [Concrete.old,w] at hA

end Orient.Swap
