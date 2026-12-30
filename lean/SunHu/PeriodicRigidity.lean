import SunHu.FrameError

/-! Rigid sixfold orientation of a whole periodic component. The
bound does not depend on the size, shape or homology of the period. -/
open LJ LJ.Local Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Rigid

def loss (S : Finset Plane) (ω : ℂ) := (∑ v ∈ S, ‖sixth v-ω‖^2)/12
theorem loss_nn (S : Finset Plane) (ω : ℂ) : 0 ≤ loss S ω := by unfold loss; positivity

namespace Atlas
variable {ι : Type*} {l : ℝ} (g : Atlas ι l)
theorem next_error (i : State ι) (k : Fin 6) :
    ‖g.edge i (k+1)-rot6 (g.edge i k)‖^2 ≤ 4*(g.q i.1)^2*l^2 := by
  have b := (g.r i.1).follow (i.2+k)
  rw [add_assoc] at b
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (by ring_nf;exact le_rfl)

theorem first (i) : ‖g.edge i 1 - rot6 (g.edge i 0)‖^2 ≤ 4*(g.q i.1)^2*l^2 :=
  g.next_error i 0

theorem second (i) :
    ‖g.edge (g.step 0 i) 1 - rot6 (g.edge (g.step 1 i) 0)‖^2 ≤
      4*(g.q (g.step 0 (g.step 1 i)).1)^2*l^2 := by
  have a : g.edge (g.step 0 (g.step 1 i)) 3 = -g.edge (g.step 1 i) 0 :=
    g.step_edge 0 _
  have b : g.edge (g.step 0 (g.step 1 i)) 4 = -g.edge (g.step 0 i) 1 := by
    rw [(g.path i).1]
    exact g.step_edge 1 _
  have e := g.next_error (g.step 0 (g.step 1 i)) 3
  rw [show (3:Fin 6)+1=4 by decide,b,a,map_neg,neg_sub_neg,norm_sub_rev] at e
  exact e

theorem single (i : State ι) (a w : Plane) (n : ‖w‖ = l) (t : ‖a-w‖ = |‖a‖-l|) :
    l^2 * loss (g.S i.1) (sixth w) ≤
      72*(242*(g.q i.1)^2*l^2+8*‖g.edge i 0-a‖^2) := by
  have lp := g.pos
  let u := g.edge i 0
  have h := radial_error lp ((g.r i.1).len (i.2+0))
  have qn : 0 ≤ g.q i.1 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) lp
  change |‖u‖-l| ≤ _ at h
  have close : ‖u-w‖ ≤ g.q i.1*l+2*‖u-a‖ := by
    have b := abs_sub_le ‖a‖ ‖u‖ l
    have v := abs_norm_sub_norm_le a u
    rw [norm_sub_rev a u] at v
    linarith [norm_sub_le_norm_sub_add_norm_sub u a w]
  let C := 242*(g.q i.1)^2*l^2+8*‖u-a‖^2
  have one (v : Plane) (m : v ∈ g.S i.1) : l^2*‖sixth v-sixth w‖^2 ≤ 144*C := by
    obtain ⟨k,rfl⟩ := g.all i m
    have e : ‖g.edge i k-turn k w‖ ≤ 11*g.q i.1*l+2*‖u-a‖ := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (turn k u) _).trans
      rw [←turn_sub,turn_norm]
      unfold u at *
      linarith [g.close i k]
    have j := pow_le_pow_left₀ (norm_nonneg _) e 2
    have z : g.edge i k ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (g.size i k).1)
    have b := squared_ray lp z ((turn_norm k w).trans n)
    rw [sixth_turn] at b
    unfold C
    linarith [sq_nonneg (11*g.q i.1*l - 2*‖u-a‖)]
  have sum := sum_le_sum one
  rw [←mul_sum,sum_const,nsmul_eq_mul,(g.r i.1).card] at sum
  unfold loss
  change _ ≤ 72*C
  norm_num at sum
  linarith




variable [Fintype ι]
theorem control (a : State ι) :
    ∃ z : Plane, (∑ i : g.component a, ‖g.edge i.val 0-z‖^2) ≤
      8*(∑ i : g.component a, (g.q i.val.1)^2)*l^2 := by
  let : Nonempty (g.component a) := ⟨⟨_,g.self a⟩⟩
  obtain ⟨z,t⟩ := (g.net a).variance
  refine ⟨z,t.trans ?_⟩
  let f := fun i : g.component a => 4*(g.q i.val.1)^2*l^2
  let e := (g.move a 1).trans (g.move a 0)
  apply (add_le_add (sum_le_sum (s:=univ) (fun i _ => g.first i.val))
    (sum_le_sum (s:=univ) (fun i _ => g.second i.val))).trans
  change (∑ i, f i) + (∑ i, f (e i)) ≤ _
  rw [Equiv.sum_comp]
  unfold f
  rw [←sum_mul,←mul_sum]
  exact le_of_eq (by ring)

theorem distortion (a : State ι) :
    ∑ i : g.component a, (g.q i.val.1)^2 ≤ 6*∑ x, (g.q x)^2 := by
  let f := fun i : State ι => (g.q i.1)^2
  apply le_trans (b:=∑ i, f i)
  · exact sum_le_sum_of_injOn (fun i : g.component a => i.val)
      Subtype.val_injective.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  change (∑ i : ι × Fin 6, (g.q i.1)^2) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum,le_refl]

theorem universal :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (∑ i, loss (g.S i) ω) ≤ 132192 * ∑ i, (g.q i)^2 := by
  rcases isEmpty_or_nonempty ι with e|ne
  · exact ⟨1,by simp,by simp⟩
  let a : State ι := ⟨Classical.arbitrary ι,0⟩
  obtain ⟨z,t⟩ := g.control a
  obtain ⟨w,u,v⟩ := nearest g.pos z
  have nw : w ≠ 0 := norm_pos_iff.mp (u.symm ▸ g.pos)
  refine ⟨sixth w,by rw [sixth,norm_pow,unitBond_unit nw,one_pow],?_⟩
  choose f hf using g.covers a
  have inj : Function.Injective f := Function.LeftInverse.injective (g:=fun i : g.component a => i.val.1) hf
  have h : (∑ i, loss (g.S i) (sixth w)) ≤ ∑ i : g.component a, loss (g.S i.val.1) (sixth w) :=
    sum_le_sum_of_injOn f inj.injOn (subset_univ _) (fun i _ => by rw [hf i])
      (fun _ _ _ => loss_nn _ _)
  apply h.trans
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos g.pos)
  have b := sum_le_sum (s:=univ) (fun i : g.component a => fun _ => g.single i.val z w u v)
  rw [←mul_sum,←mul_sum,sum_add_distrib,←sum_mul,←mul_sum,←mul_sum] at b
  linarith [mul_le_mul_of_nonneg_right (g.distortion a) (sq_nonneg l)]

end Atlas
end SunHu.Rigid

