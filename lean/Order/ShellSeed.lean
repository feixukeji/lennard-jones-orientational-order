import Order.ShellPrediction
import Order.ChartRound

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical
namespace Orient.Rec
open Concrete

theorem shell_seed {R : ℕ} {l e δ ε θ : ℝ} {S : Set Plane} {F : Plane → Plane}
    {P : Patch} {c : Plane}
    (hr : 1000000 ≤ R) (hl : 0 < l) (le : l ≤ 1) (he : 0 ≤ e) (eps : 0 ≤ ε)
    (acc : 10^8*ε ≤ δ) (prec : 10^18*e ≤ δ) (small : δ ≤ l)
    (drift : ∀ y ∈ S, ‖F y-y‖ ≤ ε*‖y-c‖)
    (lo : 1.6*(R*l) ≤ ‖P 0-c‖) (hi : ‖P 0-c‖ ≤ 2.4*(R*l))
    (p : LocalChart S l (walkRadius R) 0 P)
    (fit : gridEnergy (F ∘ P-idealMotion 0 θ l) 0 (walkRadius R) ≤ e^2) :
    ∃ v : Lattice, readZone R v ∧ ∃ t : Plane, ‖t-c‖ ≤ 2*l ∧
      let W := fun x => P (x-v)
      LocalChart S l (walkRadius R) v W ∧
        follows R l e F (idealMotion t θ l) 0 v W := by
  let a := rigidAt (F ∘ P) 0 (walkRadius R) θ l 0
  have hn := (walk_bounds hr).1
  have point := grid_point (P := F ∘ P) (v := 0) (z := 0) (n := walkRadius R)
    (θ := θ) (l := l) (by omega) he fit (by simp [rad])
  change ‖F (P 0)-a‖ ≤ _ at point
  rw [norm_sub_rev] at point
  have dist : ‖a-P 0‖ ≤ R*l/10 := by
    have size : (walkRadius R:ℝ) ≤ R := Nat.cast_le.mpr (Nat.div_le_self R 512)
    have radius : ‖P 0-c‖ ≤ 2.4*(R:ℝ) :=
      hi.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) le) (by norm_num))
    have move := (drift _ p.here).trans (mul_le_mul_of_nonneg_left radius eps)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (P 0)) _).trans
      ((add_le_add point move).trans ?_)
    have r0 : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right size he,mul_nonneg r0 hl.le,
      mul_le_mul_of_nonneg_right (acc.trans small) r0,
      mul_le_mul_of_nonneg_right (prec.trans small) r0]
  have gap := abs_norm_sub_norm_le (a-c) (P 0-c)
  rw [sub_sub_sub_cancel_right] at gap
  obtain ⟨lower,upper⟩ := abs_le.mp (gap.trans dist)
  obtain ⟨v,zone,near⟩ := chart_round (R := R) (t := a) (c := c) hl (by omega)
    (by linarith only [lo,lower]) (by linarith only [hi,upper]) θ
  let t := a-rotP θ (triPoint l v)
  refine ⟨v,zone,t,near,?_⟩
  intro W
  refine ⟨⟨?_,?_,?_⟩,θ,?_,?_⟩
  · simpa only [W,add_sub_cancel_left,zero_add] using p.frame
  · simpa only [W,add_sub_cancel_left,zero_add] using p.inj
  · intro y hy d
    simp only [W,sub_self] at d
    obtain ⟨u,hu,eq⟩ := p.covers y hy d
    refine ⟨v+u,?_,?_⟩
    · simpa only [add_sub_cancel_left,sub_zero] using hu
    · simpa only [W,add_sub_cancel_left] using eq
  · exact (energy_reindex (F ∘ P) v (walkRadius R) θ l).trans_le fit
  · intro z _
    have eq : rigidAt (F ∘ W) v (walkRadius R) θ l = idealMotion t θ l :=
      rigid_reindex (F ∘ P) v (walkRadius R) θ l
    rw [eq,sub_self,norm_zero,Nat.cast_zero,zero_mul]

end Orient.Rec
