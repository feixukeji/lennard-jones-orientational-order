import Order.StrideBudget
import Order.RadialTail
import Order.BufferFit

noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def long (phys : Bool) (a : Params) (I : G.Sites → Finset Lattice) (u : b.Space) :=
  (∑ s, ∑ v ∈ I s, pair a (edge (G.reference phys) v s) (G.diff phys u s v))/2/6

private lemma long_sum (phys : Bool) (I : G.Sites → Finset Lattice) {B ε : ℝ}
    (hb : 0 < B) (tail : (∑ z ∈ univ.biUnion I, B/‖pt z‖^8*(hex z:ℝ)^2) ≤ 6*ε)
    (v : b.Space) (H : G.Sites → Lattice → ℝ)
    (bound : ∀ s, ∀ z ∈ I s, |H s z| ≤ B/‖pt z‖^8 * ‖G.diff phys v s z‖^2) :
    |(∑ s, ∑ z ∈ I s, H s z)/2/6| ≤ ε*G.gradient phys v := by
  let V := univ.biUnion I
  have inc (s) : I s ⊆ V := fun _ hz => mem_biUnion.mpr ⟨s, mem_univ _, hz⟩
  have nn : 0 ≤ G.gradient phys v := div_nonneg (orbit_nn (G.samples phys v) e) (by norm_num)
  have total : |∑ s, ∑ z ∈ I s, H s z| ≤ 6*ε*(2*G.gradient phys v) := by
    calc
      _ ≤ ∑ s : G.Sites, ∑ z ∈ V, B/‖pt z‖^8 * ‖G.diff phys v s z‖^2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (bound s)).trans
          (sum_le_sum_of_subset_of_nonneg (inc s) fun _ _ _ => by positivity))
      _ ≤ ∑ z ∈ V, B/‖pt z‖^8 * (hex z:ℝ)^2 * (2*G.gradient phys v) := by
        rw [sum_comm]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (G.route_energy phys v z)
          (by positivity : 0 ≤ B/‖pt z‖^8)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right tail (by positivity)
  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 6)]
  linarith only [total]

private lemma long_second (phys : Bool) (a : Params) (I : G.Sites → Finset Lattice)
    (sm : ContDiff ℝ 2 (G.long phys a I))
    (reg : ∀ s, ∀ z ∈ I s, ContDiff ℝ 2 (pair a (edge (G.reference phys) z s)))
    (u v : b.Space) :
    Mod.D₂ (G.long phys a I) u v v =
      (∑ s, ∑ z ∈ I s, Mod.D₂ (pair a (edge (G.reference phys) z s))
        (G.diff phys u s z) (G.diff phys v s z) (G.diff phys v s z))/2/6 := by
  let F (s : G.Sites) (z : Lattice) := pair a (edge (G.reference phys) z s)
  have each (s) (z) (hz : z ∈ I s) :
      Mod.Line (fun t : ℝ => F s z (G.diff phys (u+t • v) s z))
        (fderiv ℝ (F s z) (G.diff phys u s z) (G.diff phys v s z))
        (Mod.D₂ (F s z) (G.diff phys u s z) (G.diff phys v s z) (G.diff phys v s z)) := by
    simp only [G.diff_linear]
    exact Mod.Line.along (reg s z hz).contDiffAt _
  have total := Mod.Line.sum (s := univ) fun s _ => Mod.Line.sum (each s)
  rw [← (Mod.Line.along (sm.contDiffAt (x := u)) v).second.deriv]
  unfold long
  simpa only [F, div_eq_inv_mul] using ((total.scale (2:ℝ)⁻¹).scale (6:ℝ)⁻¹).second.deriv

theorem long_bound (w : Window) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ a in table w, ∀ l ∈ FinVol.interval a.w,
      ∀ {b : Record} {p : Period} {y : b.Space} (G : Net b p y l a.analytic)
      (phys : Bool) (I : G.Sites → Finset Lattice),
      (∀ s, ∀ v ∈ I s, R < ‖pt v‖ ∧ l/2*‖pt v‖ ≤ ‖edge (G.reference phys) v s‖) →
      ContDiff ℝ 2 (G.long phys a I) ∧ ∀ u v : b.Space,
        |Mod.D₂ (G.long phys a I) u v v| ≤ ε*G.gradient phys v := by
  let d := baseLength w
  have hd : 0 < d := base_pos w
  obtain ⟨C,hC,ideal⟩ := Mod.ideal_bound w hd
  obtain ⟨r,hr,perturb⟩ := Mod.pair_perturbation w hd one_pos
  let B := (C+1)/d^8
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨R,hR,tail⟩ := route_tail hb (by positivity : 0 < 6*ε)
  have tol : ∀ᶠ a in table w, a.pairTol ≤ r := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 3 < 26) r⁻¹] with f hf
    exact .of_forall fun _ _ _ => (inv_anti₀ (inv_pos.mpr hr) hf.le).trans_eq (inv_inv r)
  refine ⟨R,hR,?_⟩
  filter_upwards [half_margin w, tol] with a mar small
  intro l mem b p y G phys I far
  have m : Margin a d := mar.2.1
  have low : d ≤ l/2 := by rw [mar.1] at mem; exact base_le mem
  let Z (s : G.Sites) (z : Lattice) := edge (G.reference phys) z s
  have length (s) (z) (hz : z ∈ I s) : d ≤ ‖Z s z‖ ∧ d*‖pt z‖ ≤ ‖Z s z‖ := by
    obtain ⟨big,dist⟩ := far s z hz
    have le := (mul_le_mul_of_nonneg_right low (norm_nonneg (pt z))).trans dist
    exact ⟨(le_mul_of_one_le_right hd.le (hR.trans big.le)).trans le, le⟩
  have reg (s) (z) (hz : z ∈ I s) : ContDiff ℝ 2 (pair a (Z s z)) :=
    (pair_smooth m (length s z hz).1).of_le (by norm_num)
  have sm : ContDiff ℝ 2 (G.long phys a I) := by
    unfold long
    apply ContDiff.div_const
    apply ContDiff.div_const
    refine ContDiff.sum fun s _ => ContDiff.sum fun z hz => ?_
    exact (reg s z hz).comp ((G.diff_smooth phys s z).of_le (by norm_num))
  refine ⟨sm, fun u v => ?_⟩
  rw [G.long_second phys a I sm reg]
  refine G.long_sum phys I hb (tail _ ?_) v _ ?_
  · intro z hz
    obtain ⟨s,_,h⟩ := mem_biUnion.mp hz
    exact (far s z h).1
  intro s z hz
  let x := G.diff phys u s z
  let t := G.diff phys v s z
  obtain ⟨base,scale⟩ := length s z hz
  have err := perturb a mar.1 m.beta ⟨m.tol,small⟩ (Z s z) base x t
  rw [(Mod.Line.along ((reg s z hz).contDiffAt (x := x)) t).second.deriv] at err
  have tri := abs_sub_le (Mod.D₂ (pair a (Z s z)) x t t) (Mod.ideal w (Z s z) t) 0
  rw [sub_zero, sub_zero] at tri
  refine tri.trans ((add_le_add err (ideal _ base t)).trans ?_)
  have pos := zero_lt_one.trans_le (hR.trans (far s z hz).1.le)
  unfold B
  rw [← add_mul, ← add_div, add_comm (1:ℝ) C, div_div, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ (by positivity) scale 8)) (sq_nonneg _)

end Orient.Vib.Pinned.Net
