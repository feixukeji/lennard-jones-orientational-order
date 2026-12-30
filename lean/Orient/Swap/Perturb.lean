import Orient.Swap.Strip
import Orient.Swap.LocalEnergy
import Orient.Design.Jets

/-! Changes of the plane energy along the dilated kernel segments.
Pair displacements are controlled relatively, so even a quadratic
count of pairs is affordable at the dilation scale. -/
noncomputable section
open Set LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap
variable {η b L t r s : ℝ} {U : Correction}

lemma power_change (hη : 0 < η) (hr : η ≤ r) (ht : 0 ≤ t)
    (hs : r ≤ s) (hs' : s ≤ (1+2*t)*r) {m : ℝ} (hm : 0 < m) :
    |s^(-m) - r^(-m)| ≤ η^(-m)*(m*(2*t)) := by
  have rp := hη.trans_le hr
  have l : 1 ≤ s/r := (one_le_div rp).mpr hs
  have z := zero_lt_one.trans_le l
  have e : s^(-m) = r^(-m)*(s/r)^(-m) := by
    rw [← Real.mul_rpow rp.le z.le,mul_div_cancel₀ _ rp.ne']
  have g : 1-(s/r)^(-m) ≤ m*(2*t) := by
    rw [Real.rpow_def_of_pos z]
    have lg := Real.log_le_sub_one_of_pos z
    have le := (div_le_iff₀ rp).mpr hs'
    nlinarith [Real.add_one_le_exp (Real.log (s/r)*(-m))]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos rp hs (by linarith))),e,
    neg_sub,← mul_one_sub]
  exact (mul_le_mul_of_nonneg_left g (by positivity)).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hη hr (by linarith)) (by positivity))

def pairLip (w : Window) (η : ℝ) :=
  (w.n*(η^(-w.m)*(w.m*2)) + w.m*(η^(-w.n)*(w.n*2)))/(w.m-w.n)

lemma pairLip_pos (w : Window) (hη : 0 < η) : 0 < pairLip w η := by
  have hn : 0 < w.n := by linarith [w.hn]
  have hm := hn.trans w.hm
  have d := sub_pos.mpr w.hm
  unfold pairLip
  positivity

lemma pair_change (w : Window) (hη : 0 < η) (hr : η ≤ r) (ht : 0 ≤ t)
    (hs : r ≤ s) (hs' : s ≤ (1+2*t)*r) :
    |Gen.V w.m w.n s - Gen.V w.m w.n r| ≤ pairLip w η*t := by
  have hn : 0 < w.n := by linarith [w.hn]
  have hm := hn.trans w.hm
  have d := sub_pos.mpr w.hm
  have e : Gen.V w.m w.n s - Gen.V w.m w.n r =
      (w.n*(s^(-w.m)-r^(-w.m)) - w.m*(s^(-w.n)-r^(-w.n)))/(w.m-w.n) := by
    unfold Gen.V
    ring
  rw [e,abs_div,abs_of_pos d,pairLip,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) d.le
  rw [abs_mul,abs_mul,abs_of_pos hn,abs_of_pos hm]
  exact (add_le_add (mul_le_mul_of_nonneg_left (power_change hη hr ht hs hs' hm) hn.le)
    (mul_le_mul_of_nonneg_left (power_change hη hr ht hs hs' hn) hm.le)).trans_eq (by ring)

variable {n : ℕ}

lemma sector_slope (sm : small η L b U) {x : Sector n} (σ : Fin n → Bits)
    (sep : ∀ i j, i ≠ j → η < ‖x i-x j‖) (v : Sector n) (hv : ∀ i, ‖v i‖ ≤ r) (_hb : 0 ≤ b) :
    |fderiv ℝ (fun y => sector none U σ y Finset.univ) x v| ≤ n * (2*(r*b)) := by
  let f := fun y => sector none U σ y Finset.univ
  have d : DifferentiableAt ℝ f x :=
    (sm.1.2.2 none (by simp) _ x σ sep).differentiableAt (by norm_num)
  let e := fun i k => (Pi.single i (EuclideanSpace.single k (1:ℝ)) : Sector n)
  have bound (i : Fin n) (k : Fin 2) : |fderiv ℝ f x (e i k)| ≤ b := by
    have h := sm.2.2 1 le_rfl (by decide) none rfl n x σ (fun _ => (i,some k))
      ⟨sep,fun _ _ _ _ => by simp⟩
    have eq : tree none x (fun _ : Fin 1 => (i,some k)) = 1 := by
      simp [tree,Finset.filter_singleton]
    rw [eq,mul_one] at h
    rw [← show part i k f x = fderiv ℝ f x (e i k) from part_eq d i k]
    exact h
  have decomp : v = ∑ i, ∑ k, v i k • e i k := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · ext l
      fin_cases l <;> simp [e,Finset.sum_apply,EuclideanSpace.single]
    · intro i _ ne
      simp [e,Finset.sum_apply,ne.symm]
    simp
  change |fderiv ℝ f x v| ≤ _
  rw [decomp,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2*(r*b)) fun i _ => ?_).trans_eq (by simp))
  rw [map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => r*b) fun k _ => ?_).trans_eq (by simp))
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul ((PiLp.norm_apply_le (v i) k).trans (hv i)) (bound i k)
    (abs_nonneg _) ((norm_nonneg _).trans (hv i))

lemma sector_change (sm : small η L b U) {x : Sector n} (σ : Fin n → Bits)
    (v : Sector n) (hv : ∀ i, ‖v i‖ ≤ r) (hb : 0 ≤ b)
    (sep : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, i ≠ j → η < ‖(x+t • v) i-(x+t • v) j‖) :
    |sector none U σ (x+v) Finset.univ - sector none U σ x Finset.univ| ≤
      n * (2*(r*b)) := by
  let f := fun y => sector none U σ y Finset.univ
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f (x+t • v) v) t := by
    have d : DifferentiableAt ℝ f (x+t • v) :=
      (sm.1.2.2 none (by simp) n (x+t • v) σ (sep t ht)).differentiableAt (by norm_num)
    exact d.hasFDerivAt.comp_hasDerivAt t (segment_deriv x v t)
  obtain ⟨t,ht,e⟩ := mvt zero_lt_one h
  simp only [zero_smul,add_zero,one_smul,sub_zero,one_mul] at e
  change |f (x+v) - f x| ≤ _
  rw [e]
  exact sector_slope sm σ (sep _ (Ioo_subset_Icc_self ht)) v hv hb

lemma segment_distance (hη : 0 < η) (ht : 0 ≤ t) {x y u v z : Plane}
    (h : η < ‖x-y‖) (hu : ‖u‖ ≤ η*t/8) (hv : ‖v‖ ≤ η*t/8)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let d := ‖(x+s • (t • (x-z)+u)) - (y+s • (t • (y-z)+v))‖
    ‖x-y‖ ≤ d ∧ d ≤ (1+2*t)*‖x-y‖ := by
  have eq : (x+s • (t • (x-z)+u)) - (y+s • (t • (y-z)+v)) =
      (1+s*t) • (x-y) + s • (u-v) := by module
  have hp := hs.1
  have hp' := hs.2
  have err : ‖s • (u-v)‖ ≤ s*t*‖x-y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_sub_le u v]) hp
  have lo := norm_sub_le ((1+s*t) • (x-y) + s • (u-v)) (s • (u-v))
  have hi := norm_add_le ((1+s*t) • (x-y)) (s • (u-v))
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (by positivity)] at lo
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hi
  simp only [eq]
  constructor
  · linarith
  linarith [mul_le_of_le_one_left (mul_nonneg ht (norm_nonneg (x-y))) hp']

end Orient.Swap
