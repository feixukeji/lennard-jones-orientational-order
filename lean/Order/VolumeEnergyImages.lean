import Order.VolumeEnergyDefs
import Order.GasEnergy

/-! After a second label is deleted only the pair joining it to the
marked label survives. The noncentral images of that pair cost L⁻⁶. -/
noncomputable section
open LJ LJ.Local LJ.Exp Set Filter Topology
open scoped Classical ContDiff
namespace Orient.Evo.Volume.Energy
open Thin

variable {p : Period} {R η : ℝ} {k : ℕ} {x : Args k} {w : Window}

private lemma tail (hp : 10 ≤ p.L) (hr : 0 ≤ R) (hR : 8*R ≤ p.L)
    {y : Plane} (hy : ‖y‖ ≤ 2*R) :
    Gas.images p (Subtype.val : Gas.Remote → Lattice) (kd 6) y ≤ 2 / (1+R)^6 := by
  let Y := fun u : Gas.Remote => y+p.shift u.val
  have pos : 0 < 1+R := by positivity
  refine Real.tsum_le_of_sum_le (f := fun u => kd 6 (Y u)) (fun _ => (kd_pos _ _).le) ?_
  intro S
  have sep : Sep (1+R) Y S := by
    intro i _ j _ ne
    rw [show Y i-Y j = p.shift (i.val-j.val) by rw [p.shift_sub]; unfold Y; abel]
    exact le_trans (by linarith : 1+R ≤ p.L)
      (Swap.shift_large p (sub_ne_zero.mpr fun e => ne (Subtype.ext e)))
  have far (i : Gas.Remote) : 2*(1+R) ≤ ‖Y i-0‖ := by
    have ne : i.val ≠ 0 := by simpa using i.property
    have h := norm_sub_le (y+p.shift i.val) y
    rw [add_sub_cancel_left] at h
    rw [sub_zero]
    unfold Y
    linarith [Swap.shift_large p ne]
  refine le_trans ?_ ((sum_inv_six_le pos (by linarith : 1+R ≤ 2*(1+R)) S Y sep 0
    (fun i _ => far i)).trans ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    have h : 0 < ‖Y i-0‖ := (by linarith : 0 < 2*(1+R)).trans_le (far i)
    rw [kd_six]
    exact inv_anti₀ (pow_pos h _) (pow_le_pow_left₀ h.le (by rw [sub_zero]; linarith) _)
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [show (6:ℕ) = 2+4 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le (by linarith) _) (sq_nonneg _)

private lemma remote_eq (K : Gas.Kernel w η) (hp : 4 < p.L)
    (l : List (Op k)) (x : Args k) :
    mixed l (Gas.total (K.field p)) x Finset.univ -
      mixed l (Gas.total (K.field none)) x Finset.univ =
      mixed l (Gas.total (Gas.images p (Subtype.val : Gas.Remote → Lattice) K.f)) x Finset.univ := by
  have sm {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) :
      SmoothOn l.length univ (Gas.total (k := k) g) :=
    fun A => ((Gas.smooth_total hg A).of_le (by simp)).contDiffOn
  have hg := K.smooth_images hp Function.injective_id
  rw [← Gas.images_sub _ (K.summable hp),Gas.total_sub,
    mixed_sub isOpen_univ (sm hg) (sm K.smooth) l le_rfl (Set.mem_univ x)]
  rfl

def PairTail (w : Window) (η C : ℝ) :=
  ∀ p : Period, 10+η ≤ p.L → ∀ z R, 0 ≤ R → 8*R ≤ p.L →
  ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k) (i : Fin k), o.1 ≠ i →
    (∀ j, x j ∈ Metric.closedBall z R) → (∀ i j, i ≠ j → η < ‖x i-x j‖) →
    |mixed [(i,none),o] (sector p (gasEnergy w) σ) x Finset.univ -
      mixed [(i,none),o] (sector none (gasEnergy w) σ) x Finset.univ| ≤ C/(1+R)^6

lemma pair_tail (w : Window) (hη : 0 < η) : ∃ C, 0 < C ∧ PairTail w η C := by
  obtain ⟨K⟩ := Gas.kernel w hη
  obtain ⟨A,hA,b⟩ := K.uniform
  refine ⟨A*2,by positivity,fun p hL z R hr hR k x σ o i ne ball sep => ?_⟩
  have hp : 4 < p.L := by linarith
  have hl : ∀ q, some p = some q → 10+η ≤ q.L := by rintro _ e; cases e; exact hL
  rw [Gas.mixed_congr (Gas.model K hη hl (Gas.near_sep hR ball sep) σ),
    Gas.mixed_congr (Gas.model K hη (q := none) (by simp) sep σ),remote_eq K hp]
  let v := (Subtype.val : Gas.Remote → Lattice)
  have hv : Function.Injective v := Subtype.val_injective
  let W (j : Fin k) := if j = i then A*2/(1+R)^6 else 0
  have nn (j) : 0 ≤ W j := by unfold W; split <;> positivity
  refine (Gas.row_bound (K.smooth_images hp hv) [(i,none),o] x o (by simp) W nn ?_).trans_eq
    (by simp [W])
  intro j covers n hn
  have eq : i = j := (covers (i,none) (by simp)).resolve_left ne.symm
  subst j
  have pair (u t) : ‖iteratedFDeriv ℝ n (Gas.images p v K.f) (x u-x t)‖ ≤ W i := by
    have h := tail (by linarith : 10 ≤ p.L) hr hR (Gas.near_pair ball u t)
    refine (K.bound_images hp hv (b n (hn.trans (by simp))) _).trans ?_
    unfold W
    rw [ite_eq_left rfl,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h hA.le
  exact ⟨pair _ _,pair _ _⟩

end Orient.Evo.Volume.Energy
