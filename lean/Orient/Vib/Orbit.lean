import Orient.Design.Energy

/-! Sixfold summation on the same Euclidean cut as `smoothEnergy`. -/
noncomputable section
open LJ LJ.Local Finset
namespace Orient.Vib

abbrev pt := triPoint 1
def R (v : Lattice) : Lattice := (-v.2,v.1+v.2)
def side (h j : ℕ) : Lattice := ((h:ℤ)-j,j)
def e : Lattice := (1,0)
def orbit (F : Lattice → ℝ) (v : Lattice) := F v + F (R v) + F (R (R v))
def shell (F : Lattice → ℝ) (h : ℕ) := ∑ j ∈ range h, orbit F (side h j)

lemma R_sub (v w : Lattice) : R (v-w) = R v - R w := by
  ext <;> simp [R] <;> ring
lemma R_add (v w : Lattice) : R (v+w) = R v + R w := by
  ext <;> simp [R] <;> ring
lemma R_two (v : Lattice) : R (R v) = R v - v := by
  ext <;> simp [R]; ring
lemma R_three (v : Lattice) : R (R (R v)) = -v := by
  rw [R_two,R_two]; abel
lemma R_neg (v : Lattice) : R (-v) = -R v := by ext <;> simp [R]; ring
lemma pt_R (v : Lattice) : pt (R v) = rot6 (pt v) := by
  ext i
  fin_cases i
  · simp [pt,triPoint,R,rot6_apply0]
    linear_combination (v.2:ℝ)/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · simp [pt,triPoint,R,rot6_apply1]
    ring
@[simp] lemma norm_R (v : Lattice) : ‖pt (R v)‖ = ‖pt v‖ := by
  rw [pt_R,LinearIsometryEquiv.norm_map]
lemma pt_neg (v : Lattice) : pt (-v) = -pt v := by
  ext i; fin_cases i <;> simp [pt,triPoint]; ring
lemma pt_scale (l : ℝ) (v : Lattice) : triPoint l v = l • pt v := by
  ext i; fin_cases i <;> simp [pt,triPoint]
lemma norm_sq (v : Lattice) :
    ‖pt v‖^2 = (v.1:ℝ)^2 + (v.1:ℝ)*v.2 + (v.2:ℝ)^2 := by
  rw [norm_triPoint_sq,one_pow,one_mul,hexNat_cast]
lemma side_sq (h j : ℕ) :
    ‖pt (side h j)‖^2 = (h:ℝ)^2 - h*j + (j:ℝ)^2 := by
  rw [norm_sq]
  simp [side]; ring
lemma side_lower (h j : ℕ) : 3*(h:ℝ)^2 ≤ 4*‖pt (side h j)‖^2 := by
  rw [side_sq]; nlinarith [sq_nonneg ((h:ℝ)-2*j)]
lemma far_side {h : ℕ} (hh : 2 ≤ h) (j : ℕ) : 3 ≤ ‖pt (side h j)‖^2 := by
  have : (2:ℝ) ≤ h := by exact_mod_cast hh
  nlinarith [side_lower h j]
@[simp] lemma norm_e : ‖pt e‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  simp [norm_sq,e]

lemma offsets_iff (v : Lattice) (s : ℝ) :
    v ∈ Concrete.offsets s ↔ v ≠ 0 ∧ ‖pt v‖ ≤ s := by
  simp only [Concrete.offsets,mem_filter,mem_erase,ne_eq]
  refine ⟨fun H => ⟨H.1.1,H.2⟩,fun H => ⟨⟨H.1,?_⟩,H.2⟩⟩
  have w := Nat.le_ceil (2*s)
  have a : |(v.1:ℝ)| ≤ ↑⌈2*s⌉₊ := by
    refine le_trans (b := 2*‖pt v‖) ?_ (by linarith [H.2])
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,norm_sq]
    nlinarith [sq_nonneg ((v.1:ℝ)+2*v.2)]
  have b : |(v.2:ℝ)| ≤ ↑⌈2*s⌉₊ := by
    refine le_trans (b := 2*‖pt v‖) ?_ (by linarith [H.2])
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,norm_sq]
    nlinarith [sq_nonneg ((v.2:ℝ)+2*v.1)]
  simp only [Concrete.box,mem_product,mem_Icc]
  exact_mod_cast And.intro (abs_le.mp a) (abs_le.mp b)

lemma R_mem {v : Lattice} {s : ℝ} (hv : v ∈ Concrete.offsets s) :
    R v ∈ Concrete.offsets s := by
  rw [offsets_iff] at hv ⊢
  rw [norm_R]
  refine ⟨fun h => hv.1 ?_,hv.2⟩
  simpa [R_three] using congrArg (fun p => -R (R p)) h |>.trans (show -R (R 0) = 0 by decide)

lemma sum_R (F : Lattice → ℝ) (s : ℝ) :
    ∑ v ∈ Concrete.offsets s, F (R v) = ∑ v ∈ Concrete.offsets s, F v := by
  refine sum_bij' (fun v _ => R v) (fun v _ => R (R (R (R (R v))))) (fun _ h => R_mem h)
    (fun _ h => R_mem (R_mem (R_mem (R_mem (R_mem h))))) ?_ ?_ (fun _ _ => rfl)
  all_goals intro v _; rw [R_three,R_three,neg_neg]

private def slice (F : Lattice → ℝ) (v : Lattice) : ℝ :=
  if 0 < v.1 ∧ 0 ≤ v.2 then F v else 0

private lemma slice_sum (F : Lattice → ℝ) (s : ℝ) :
    ∑ v ∈ Concrete.offsets s, slice F v =
      ∑ h ∈ range (2*⌈2*s⌉₊+1), ∑ j ∈ range h,
        if ‖pt (side h j)‖ ≤ s then F (side h j) else 0 := by
  simp only [slice,← sum_filter]
  rw [sum_sigma']
  refine sum_bij' (fun v _ => (⟨(v.1+v.2).toNat,v.2.toNat⟩ : Σ _ : ℕ, ℕ))
    (fun t _ => side t.1 t.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have a := (offsets_iff _ _).mp (mem_filter.mp hv).1
    have b := (mem_filter.mp hv).2
    simp only [Concrete.offsets,mem_filter,mem_erase,Concrete.box,mem_product,mem_Icc] at hv
    simp only [mem_sigma,mem_range,mem_filter]
    unfold side
    rw [Int.toNat_of_nonneg (show 0 ≤ v.1+v.2 by omega),Int.toNat_of_nonneg b.2,
      add_sub_cancel_right,Prod.mk.eta]
    exact ⟨by omega,by omega,a.2⟩
  · rintro ⟨h,j⟩ hj
    simp only [mem_sigma,mem_filter,mem_range] at hj
    rw [mem_filter,offsets_iff]
    exact ⟨⟨by simp [side]; omega,hj.2.2⟩,by simp [side]; omega⟩
  · intro v hv
    have b := (mem_filter.mp hv).2
    ext <;> simp [side] <;> omega
  · rintro ⟨h,j⟩ _
    simp [side]
  · intro v hv
    have b := (mem_filter.mp hv).2
    congr 1; ext <;> simp [side] <;> omega

set_option maxHeartbeats 600000 in
private lemma partition (F : Lattice → ℝ) (he : ∀ v, F (-v) = F v)
    (v : Lattice) (hv : v ≠ 0) :
    let A := slice (orbit F)
    A v + A (R v) + A (R (R v)) + A (-v) + A (-(R v)) + A (-(R (R v))) =
      orbit F v := by
  have u (p) : orbit F (R p) = orbit F p := by unfold orbit; rw [R_three,he]; ring
  have w (p) : orbit F (-p) = orbit F p := by simp [orbit,R_neg,he]
  simp only [slice,w,u]
  obtain ⟨a,b⟩ := v
  simp [R] at hv ⊢
  split_ifs <;> first | omega | ring

def cut (s : ℝ) (F : Lattice → ℝ) (v : Lattice) :=
  if ‖pt v‖ ≤ s then F v else 0

lemma orbit_cut (s : ℝ) (F : Lattice → ℝ) (v : Lattice) :
    orbit (cut s F) v = if ‖pt v‖ ≤ s then orbit F v else 0 := by
  simp only [orbit,cut,norm_R]; split <;> simp

theorem sum_offsets (s : ℝ) (F : Lattice → ℝ) (he : ∀ v, F (-v) = F v) :
    ∑ v ∈ Concrete.offsets s, F v =
      2 * ∑ h ∈ range (2*⌈2*s⌉₊+1), shell (cut s F) h := by
  let A := slice (orbit F)
  have p (v) (hv : v ∈ Concrete.offsets s) :
      A v + A (R v) + A (R (R v)) + A (R (R (R v))) +
      A (R (R (R (R v)))) + A (R (R (R (R (R v))))) =
      F v + F (R v) + F (R (R v)) := by
    simp only [R_three,R_neg]
    exact partition F he v ((offsets_iff _ _).mp hv).1
  have h := sum_congr rfl p
  simp only [sum_add_distrib] at h
  have t (G : Lattice → ℝ) := sum_R G s
  rw [t (fun v => A (R (R (R (R v))))), t (fun v => A (R (R (R v)))),
    t (fun v => A (R (R v))),t (fun v => A (R v)), t A, t (fun v => F (R v)),t F] at h
  simp only [shell,orbit_cut]
  rw [← slice_sum]
  unfold A at h
  linarith

end Orient.Vib
