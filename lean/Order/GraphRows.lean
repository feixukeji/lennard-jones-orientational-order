import Order.WallSites
import Orient.Vib.Mod.Rows

/-! Moment bounds for all walls meeting one free vertex. A deletion
can remove arbitrary occurrences, even within a repeated test list. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {m : ℕ}

def strength (a : Params) (n : ℕ) (w : TestIndex b m) (z : InputVec b) :=
  Radial.strength (Radial.join n) ‖G.operator a w z‖

def rowCost (a : Params) (n u : ℕ) (I : Finset (TestIndex b m)) (i : Fin b.free)
    (z : InputVec b) :=
  ∑ w ∈ G.incident i m ∩ I, ((2:ℝ)^w.2.1.val)^u * G.strength a n w z

lemma strength_nn (a : Params) (n : ℕ) (w : TestIndex b m) (z : InputVec b) :
    0 ≤ G.strength a n w z := Radial.positive (Radial.join_mem n).2 _

lemma rowCost_nn (a : Params) (n u : ℕ) (I : Finset (TestIndex b m)) (i : Fin b.free)
    (z : InputVec b) : 0 ≤ G.rowCost a n u I i z :=
  sum_nonneg fun w _ => mul_nonneg (by positivity) (G.strength_nn _ _ w _)

lemma rowCost_cont (a : Params) (n u : ℕ) (I : Finset (TestIndex b m)) (i : Fin b.free) :
    Continuous (G.rowCost a n u I i) := by
  have d := Radial.smooth (Radial.join_mem n).2
  refine continuous_finsetSum _ fun w _ => continuous_const.mul ?_
  exact ((d.continuous_deriv (by norm_num)).add
    ((contDiff_succ_iff_deriv (n := 1) |>.mp d).2.2.continuous_deriv_one)).comp
      (G.operator a w).continuous.norm

lemma incident_le (I : Finset (TestIndex b m)) (i : Fin b.free) :
    ∑ w ∈ G.incident i m ∩ I, (1/16:ℝ)^w.2.1.val ≤ 6*24300 :=
  (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => by positivity)).trans
    (G.incidence i m)

lemma row_power (a : Params) (n u : ℕ) (I : Finset (TestIndex b m)) (i : Fin b.free)
    (z : InputVec b) {k : ℕ} (hk : k ≠ 0) :
    G.rowCost a n u I i z ^ k ≤ (6*24300:ℝ)^k *
      ∑ w ∈ G.incident i m ∩ I, (((2:ℝ)^w.2.1.val)^(u+4))^k * G.strength a n w z ^ k := by
  let f (w : TestIndex b m) := ((2:ℝ)^w.2.1.val)^(u+4) * G.strength a n w z
  let h (w : TestIndex b m) := (1/16:ℝ)^w.2.1.val
  have cancel (w) : h w * f w = ((2:ℝ)^w.2.1.val)^u * G.strength a n w z := by
    unfold h f
    rw [pow_add,pow_right_comm _ _ 4,← mul_assoc,mul_left_comm,← mul_pow]
    norm_num
  have pay := Mod.weighed_pow _ f h
    (fun w => mul_nonneg (by positivity) (G.strength_nn _ _ w _))
    (fun w => by unfold h; positivity) (G.incident_le I i) hk
  simp_rw [cancel] at pay
  simpa only [f,mul_pow,rowCost] using pay

theorem row_budget (u : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∃ K > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β →
      1 ≤ c*a.b^2/18432*a.β →
      (∀ w ∈ I, G.chartAt (G.root w.1) (8*2^w.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ i,
      Budget (probability (P.energy t)) (fun z => G.rowCost a n u I i z ^ k) K := by
  obtain ⟨M,hM,H⟩ := strong_wall hk
  let b₀ := (((u+4)*k+4).factorial:ℝ)
  have bp : 0 < b₀ := by unfold b₀; positivity
  refine ⟨(6*24300:ℝ)^k*(M*b₀*(6*24300)),by positivity,?_⟩
  intro b p y l q c C t F G m I a n h hc hC hb hβ size atlas P ht i
  have rate : 1 ≤ (c+t/6)*a.b^2/18432*a.β := by
    refine size.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have pay (w) (hw : w ∈ G.incident i m ∩ I) :
      Budget (probability (P.energy t))
        (fun z => (((2:ℝ)^w.2.1.val)^(u+4))^k * G.strength a n w z ^ k)
        (M*b₀*(1/16:ℝ)^w.2.1.val) := by
    have live := (mem_inter.mp hw).2
    refine ((H h hc hC hb hβ P ht w live (atlas w live)).mul (by positivity)).mono ?_
    rw [mul_left_comm,neg_mul _ a.β,mul_assoc M b₀]
    exact mul_le_mul_of_nonneg_left (Mod.incidence_decay w.2.1.val u k rate) hM.le
  have budget := ((Budget.sum pay).mono (show _ ≤ M*b₀*(6*24300) by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (G.incident_le I i) (by positivity))).mul
      (by positivity : 0 ≤ (6*24300:ℝ)^k)
  refine budget.major ?_ (fun z => G.row_power a n u I i z hk)
  exact budget.1.mono_nonneg ((G.rowCost_cont a n u I i).pow k).aestronglyMeasurable
    (.of_forall fun _ => pow_nonneg (G.rowCost_nn _ _ _ _ _ _) _)
    (.of_forall fun z => G.row_power _ _ _ _ _ z hk)

end Orient.Vib.Pinned.Net
