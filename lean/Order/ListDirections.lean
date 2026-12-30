import Order.JointShieldBound
import Order.SumDirections

/-! Joint variation in the spacing and in the displacement field.
Summing the affine subtraction over sites before differentiating
keeps the derivative order in the rank expansion at two. -/
noncomputable section
open LJ Finset Real Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {a : Params} {U : Correction} {x L : ℝ}

lemma total_second (m : Margin a x) (reg : Regular a.η L U)
    (u v : Field M) (h : ℝ) :
    D₂ (totalList a U) (x,u) (h,v) (h,v) =
      ∑ k ∈ levels a M, ∑ i, D₂ (partList a U k i) (x,u) (h,v) (h,v) := by
  let D (k) (i : Sites M) := fderiv ℝ (partList a U k i) (x,u) (h,v)
  let E (k) (i : Sites M) := D₂ (partList a U k i) (x,u) (h,v) (h,v)
  have s (k) : Line (fun t : ℝ => ∑ i, partList a U k i ((x,u)+t • (h,v)))
      (∑ i, D k i) (∑ i, E k i) :=
    Line.sum (s := univ) (fun i _ => Line.along (joint_list m reg k i u) (h,v))
  exact (Line.along (joint_total m reg u) (h,v)).second.unique
    (Line.sum (s := levels a M) (fun k _ => s k)).second

theorem list_joint_bound {B η τ : ℝ} (hb : 0 ≤ B) (he : 0 < η) (ht : 0 < τ) :
    ∃ A > 0, ∀ {a : Params} {x L δ : ℝ} {U : Correction}, Margin a x → 1 ≤ a.β →
      a.η = η → a.pairTol = τ → listRadius a = B →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ {M : ℕ} (u v : Field M) (h : ℝ),
        |D₂ (totalList a U) (x,u) (h,v) (h,v)| ≤ A*δ*(sites M*h^2+edges v) := by
  obtain ⟨A,ha,cut⟩ := shield_joint_bound hb he ht
  obtain ⟨C,hc,term⟩ := term_second he hb
  have cp := zero_lt_one.trans_le hc
  have hp : 0 ≤ pathCost B := by unfold pathCost; positivity
  refine ⟨5*(C+A)*(1+pathCost B),by positivity,?_⟩
  intro a x L δ U m hβ eta tol rad reg norm hd M u v h
  subst η τ B
  rw [total_second m reg]
  let K := (C+A)*δ
  have t : 0 ≤ K := by unfold K; positivity
  refine le_trans (sum_directions hb t v h _ ?_) (le_of_eq (by unfold K; ring))
  intro k _ i
  let V := insert 0 (offsets (listRadius a*2^k))
  obtain ⟨d,mem,maxi⟩ := V.exists_max_image (fun j => ‖relative i v j‖) (insert_nonempty _ _)
  refine ⟨d,mem,?_⟩
  let R := ‖relative i v d‖
  have lim : Continuous (fun D : ℝ => K*(3/32:ℝ)^k*(((2:ℝ)^k)^2*h^2+D^2)) := by fun_prop
  apply ge_of_tendsto (lim.continuousWithinAt (x := R) (s := Set.Ioi R))
  filter_upwards [self_mem_nhdsWithin] with D r
  have lt : R < D := r
  obtain ⟨l,e,g,b⟩ := cut m hβ rfl rfl rfl reg norm hd k h (relative i u) (relative i v) D
    (by simp [relative,at_zero]) (by simp [relative,at_zero]) ((norm_nonneg _).trans_lt lt)
    (fun j hj => (maxi j hj).trans lt.le)
  obtain ⟨l',e',g',b'⟩ := term rfl reg norm hd (by linarith [m.eta,m.gap] : a.η < x) k h
  have line : Line (fun s : ℝ => partList a U k i ((x,u)+s • (h,v))) (l'-l) (e'-e) := by
    apply (g'.sub g).congr
    apply Eventually.of_forall
    intro s
    have rel : relative i (u+s • v) = relative i u+s • relative i v :=
      funext fun j => relative_line _ _ _ _ _
    simp only [partList,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,rel]
  rw [(Line.along (joint_list m reg k i u) (h,v)).second.unique line.second]
  refine (abs_sub _ _).trans ((add_le_add b' b).trans ?_)
  unfold K
  linarith only [show 0 ≤ C*δ*(3/32:ℝ)^k*D^2 by positivity]

end Orient.Vib.Mod
