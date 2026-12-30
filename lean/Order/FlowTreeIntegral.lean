import Order.FlowTreeSpan
import Order.FlowTreeRedirect

/-! Eliminate the common centre against a sum of single integrable edges. -/
noncomputable section
open LJ MeasureTheory Finset
open scoped Classical
namespace Orient.Evo.FlowTree
open Thin Thin.Cluster

variable {p : Period} {L : List Plane}

private lemma meas_index (L : List Plane) (i : Fin (L.length+1)) :
    Measurable fun z => atIndex L z i := by
  by_cases hi : i = 0
  · subst i
    exact measurable_id
  rw [show (fun z => atIndex L z i) = fun _ : Plane => atIndex L 0 i from
    funext fun z => (at_ne hi z 0).1]
  exact measurable_const

private lemma meas_edge (p : Period) {x y : Plane → Plane} (hx : Measurable x)
    (hy : Measurable y) : Measurable fun z => K6 p (x z) (y z) := by
  have h : Measurable fun z => d p (x z) (y z) :=
    Measurable.iInf fun v => ((hx.sub hy).add_const (p.shift v)).norm
  exact ((measurable_const.add h).pow_const (6 : ℕ)).inv

private lemma meas_term {n : ℕ} (p : Period) (x : Plane → Fin n → Plane)
    (hm : ∀ i, Measurable fun z => x z i) (f : Fin n → Fin n) :
    Measurable fun z => term p (x z) f := by
  unfold term
  exact Finset.measurable_fun_prod univ
    (f := fun i z => K6 p (x z i) (x z (f i))) fun i _ => meas_edge p (hm i) (hm (f i))

private lemma meas_sum {n : ℕ} (p : Period) (x : Plane → Fin n → Plane)
    (hm : ∀ i, Measurable fun z => x z i) :
    Measurable fun z => ∑ f ∈ parents n, term p (x z) f := by
  exact Finset.measurable_fun_sum (parents n)
    (f := fun f z => term p (x z) f) fun f _ => meas_term p x hm f

private lemma measurable_tree (p : Period) (L : List Plane) :
    Measurable fun z => flowTree p (z::L) := by
  have e : (fun z => flowTree p (z::L)) =
      fun z => ∑ f ∈ parents (L.length+1), term p (atIndex L z) f :=
    funext fun z => expansion p (z::L)
  rw [e]
  exact meas_sum p (atIndex L) (meas_index L)

def major (p : Period) (L : List Plane) (z : Plane) := ∑ y ∈ L.toFinset, K6 p y z

lemma pointwise (p : Period) (lo : 1 ≤ L.length) (hi : L.length ≤ 7) (z : Plane) :
    flowTree p (z::L) ≤ count * (loss * flowTree p L) * major p L z := by
  have nn : 0 ≤ major p L z := sum_nonneg fun _ _ => (K6_pos _ _ _).le
  have h := mul_nonneg loss_pos.le (pos p L).le
  rw [mul_assoc count]
  refine sum_terms p (by simp; omega) (mul_nonneg h nn) fun f hf => ?_
  obtain ⟨y,hy,red⟩ := eliminate_edge p z lo hi hf
  have span := grow_cons p (L := L) (z := y) hf
  have sub : term p (atIndex L y) f ≤ flowTree p L :=
    span.le_tree (insert_eq_of_mem (List.mem_toFinset.mpr hy))
  have edge : K6 p y z ≤ major p L z :=
    single_le_sum (f := fun a => K6 p a z) (fun _ _ => (K6_pos _ _ _).le)
      (List.mem_toFinset.mpr hy)
  refine red.trans ?_
  rw [mul_comm (K6 p y z)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left sub loss_pos.le) edge (K6_pos _ _ _).le h

private lemma major_bound (hp : 4 < p.L) (hi : L.length ≤ 7) :
    IntegrableOn (major p L) p.domain ∧
    (∫ z in p.domain, major p L z) ≤ 7 * Thin.Cluster.cost := by
  have h (y : Plane) (_ : y ∈ L.toFinset) : IntegrableOn (K6 p y) p.domain :=
    (K6_integral hp y).1.int
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold major
  rw [integral_finsetSum _ h]
  have b (y : Plane) (_ : y ∈ L.toFinset) : (∫ z in p.domain, K6 p y z) ≤ Thin.Cluster.cost :=
    (K6_integral hp y).2.trans (le_add_of_nonneg_left zero_le_one)
  refine (sum_le_card_nsmul _ _ _ b).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.toFinset_card_le.trans hi) cost_pos.le

lemma integrate (hp : 4 < p.L) (lo : 1 ≤ L.length) (hi : L.length ≤ 7) :
    IntegrableOn (fun z => flowTree p (z::L)) p.domain ∧
    (∫ z in p.domain, flowTree p (z::L)) ≤
      (count * loss * (7 * Thin.Cluster.cost)) * flowTree p L := by
  obtain ⟨hm,b⟩ := major_bound hp hi
  let C := count * (loss * flowTree p L)
  have nn : 0 ≤ C := mul_nonneg (zero_le_one.trans count_one)
    (mul_nonneg loss_pos.le (pos p L).le)
  have m := hm.const_mul C
  have it : IntegrableOn (fun z => flowTree p (z::L)) p.domain := by
    refine m.mono' (measurable_tree p L).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (pos p _).le]
      exact pointwise p lo hi z
  refine ⟨it,(integral_mono it m (pointwise p lo hi)).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left b nn).trans_eq (by unfold C; ac_rfl)

end Orient.Evo.FlowTree
