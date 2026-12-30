import Order.MeanGap
import Order.TrialAngle
import Orient.Rec.Fibre.Hex

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Rec
open Concrete

def hexDisc (v : Lattice) (n : ℕ) := (Concrete.ball n).image (v+·)

lemma hex_card (v : Lattice) (n : ℕ) : n^2 ≤ (hexDisc v n).card := by
  have sub : gridBox v (n/2) ⊆ hexDisc v n := by
    intro x hx
    refine mem_image.mpr ⟨x-v,Fibre.in_ball.mpr ?_,add_sub_cancel ..⟩
    simp only [grid_mem,hex,rad] at hx ⊢
    omega
  refine le_trans ?_ (card_le_card sub)
  rw [grid_card]
  exact Nat.pow_le_pow_left (by omega) _

lemma hex_sub {v w : Lattice} {m n : ℕ} (d : rad (w-v)+m ≤ n) :
    hexDisc w m ⊆ gridBox v n := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have bound : rad u ≤ m := (max_le_iff.mp (Fibre.in_ball.mp hu)).1
  simp only [grid_mem,rad,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at d bound ⊢
  omega

lemma hex_mean (P : Patch) (v : Lattice) (n : ℕ) :
    mean (hexDisc v n) P = mean (Concrete.ball n) (fun x => P (v+x)) := by
  rw [mean,mean,hexDisc,card_image_of_injective _ (add_right_injective v),
    sum_image (add_right_injective v).injOn]

lemma hex_rotated (P : Patch) (n : ℕ) (k : Fin 6) :
    mean (Concrete.ball n) (P ∘ turn k false) = mean (Concrete.ball n) P := by
  unfold mean
  congr 1
  refine sum_bij (fun v _ => turn k false v) (fun _ h => (Fibre.turn_mem _ _).mpr h)
    (fun _ _ _ _ e => Fibre.turn_inj k e) ?_ (fun _ _ => rfl)
  intro v hv
  refine ⟨turn (-k) false v,(Fibre.turn_mem _ _).mpr hv,?_⟩
  rw [Fibre.turn_turn,add_neg_cancel,Fibre.turn_id]

private lemma hex_point_sum (n : ℕ) (l : ℝ) :
    ∑ u ∈ Concrete.ball n, triPoint l u = 0 := by
  refine sum_involution (fun u _ => -u) ?_ ?_ ?_ (fun u _ => neg_neg u)
  · intro u _
    rw [← triPoint_add,add_neg_cancel,triPoint_zero]
  · intro u _ ne e
    have h : u = 0 := by
      simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero] at e ⊢
      omega
    exact ne (h ▸ triPoint_zero l)
  intro u hu
  simp only [Fibre.in_ball,hex,rad,Prod.fst_neg,Prod.snd_neg] at hu ⊢
  omega

theorem hex_rigid (t : Plane) (θ l : ℝ) (v : Lattice) (n : ℕ) :
    mean (hexDisc v n) (idealMotion t θ l) = idealMotion t θ l v := by
  have nz : ((Concrete.ball n).card:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_pos.mpr ⟨0,Fibre.zero_mem n⟩)).ne'
  have affine (x : Lattice) :
      idealMotion t θ l (v+x) = idealMotion t θ l v + rotP θ (triPoint l x) := by
    simp only [idealMotion,triPoint_add,map_add,add_assoc]
  rw [hex_mean,mean]
  simp_rw [affine]
  rw [sum_add_distrib,← map_sum,hex_point_sum,map_zero,add_zero,sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ nz]

end Orient.Rec
