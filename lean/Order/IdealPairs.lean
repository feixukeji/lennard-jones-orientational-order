import Order.CutTail

noncomputable section
open LJ LJ.Local LJ.Exp Set Filter Real
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {r : Run} {j : ℕ} {p : Period} [NeZero (r.a.M j)]

theorem ideal_pairs (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a) (s : r.Spaced j)
    (t : TailSmall r.a) (ref : r.reference j p) {u : Field (r.a.M j)}
    (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane)
    (inj : Function.Injective (net r j p u x))
    (card : (physical p (placeField r j p u x)).card = r.a.M j ^ 2) :
    |r.a.β * p.energy r.a.w.m r.a.w.n (points (physical p (placeField r j p u x))) -
      (r.a.β*(r.a.M j:ℝ)^2*eT r.a.w.m r.a.w.n (r.tRef j) + pairPart r.a (r.spacing j) u)| ≤
      r.a.β * (r.a.M j:ℝ)^2 * pairRemainder r.a (r.a.M j) := by
  let a := r.a
  let l := r.spacing j
  let I := offsets (a.M j/4:ℝ)
  let E := eT a.w.m a.w.n (r.tRef j)
  let T := pairRemainder a (a.M j)
  have η := v.2.2.1
  have b := v.2.2.2.2.2.2.2.1
  have β := c.1
  have low : 16*r.a.η ≤ l := sm.2.2 _ (s.1 j le_rfl).1
  have lp : 0 < l := by linarith
  have tiny : 1620*r.a.b ≤ r.a.pairTol*l := t.2.1.trans
    (mul_le_mul_of_nonneg_left (by linarith : r.a.η ≤ l) t.1.le)
  have hm : 4 ≤ r.a.M j := by
    have := NeZero.pos (r.a.M j)
    unfold Params.M at *
    omega
  have base : E = (1/2:ℝ) * ∑' v : Nonzero, V a (triPoint l v.val) :=
    (latEnergy_ell (hn a.w) a.w.hm (show 0 < r.tRef j by
      linarith [v.2.2.2.1,(s.1 j le_rfl).1.1])).symm
  have lat := cut_tail η hm (triPoint l) (tri_zero _) (fun i k => by
    rw [triPoint_sub,norm_scaled lp.le]
    exact mul_le_mul_of_nonneg_right (by linarith only [low,η]) (norm_nonneg _))
  let F := fun i => ∑' w : Nonzero, V a (rel a l u i w.val)
  let D := fun i => ∑ w ∈ I, (V a (rel a l u i w) - V a (triPoint l w))
  have point (i) : |F i - (2*E + D i)| ≤ 2*T := by
    have sep (v w : Lattice) : a.η * ‖Rigid.T (v-w)‖ ≤
        ‖rel a l u i v-rel a l u i w‖ := by
      have far : r.a.η ≤ l-1620*r.a.b := by linarith only [low,η,sm.2.1,b]
      linarith only [(abs_le.mp (rel_distance h b β lp i v w)).1,
        mul_le_mul_of_nonneg_right far (norm_nonneg (Rigid.T (v-w)))]
    have refi := cut_tail η hm (rel a l u i) (rel_zero ..) sep
    unfold F D T I
    rw [base,Finset.sum_sub_distrib,abs_le]
    unfold a
    constructor <;> linarith only [(abs_le.mp refi).1,(abs_le.mp refi).2,
      (abs_le.mp lat).1,(abs_le.mp lat).2]
  have g := (Finset.abs_sum_le_sum_abs (s := Finset.univ) (fun i => F i - (2*E + D i))).trans
    (Finset.sum_le_sum (fun i _ => point i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at g
  rw [energy_images ref inj card,pair_exact h b β lp tiny]
  change |a.β*(1/2 * ∑ i, F i) - (a.β*(a.M j:ℝ)^2*E + a.β/2*(∑ i, D i))| ≤
    a.β*(a.M j:ℝ)^2*T
  rw [abs_le]
  have pos : 0 ≤ a.β := β.le
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp g).1 pos,
    mul_le_mul_of_nonneg_left (abs_le.mp g).2 pos]

end Orient.Evo.Low
