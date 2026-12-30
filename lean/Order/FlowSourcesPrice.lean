import Order.FlowSourcesScale

/-! Integrate the spatial part of the source. At first order the local
disc and the attached tree each cost a factor of R². For the higher
orders the tree integral already suffices before division by R². -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Flow.Source
open Concrete

variable {r : Run} {j : ℕ} {p : Period} {P : ℝ} {L : List Plane}

private lemma disc (h : Scale r j p P) (x : Plane) :
    let D := fun z => if Swap.Close p (p.wrap x) (2*nearRadius r.a j) z then (1:ℝ) else 0
    IntegrableOn D p.domain ∧
    (∫ z in p.domain, D z) ≤ discCost r.a * (r.a.R j:ℝ)^2 := by
  intro D
  let S := {z | Swap.Close p (p.wrap x) (2*nearRadius r.a j) z}
  have m : MeasurableSet S := Swap.close_meas ..
  have e : D = S.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp only [D, S, indicator, mem_ofPred_eq]
  rw [e]
  refine ⟨(integrableOn_const (C := (1:ℝ)) p.domain_lt_top.ne).indicator m, ?_⟩
  rw [setIntegral_indicator m, setIntegral_const, smul_eq_mul, mul_one]
  have kn := Swap.K_large r.a
  have nn : 0 ≤ 2*nearRadius r.a j := by unfold nearRadius; positivity
  refine (Swap.close_area (p.wrap_spec x).1 nn h.fit).trans_eq ?_
  unfold nearRadius discCost
  ring

private lemma singleton (p : Period) (x : Plane) : flowTree p [x] = 1 := by
  simp [flowTree, tree, Finset.filter_singleton]

private lemma first_bound (h : Scale r j p P) (x : Plane) :
    IntegrableOn (fun z => first r j p z x) p.domain ∧
    massFactor r j P * (∫ z in p.domain, first r j p z x) ≤
      expense r j 1 * flowTree p [x] * (r.a.R j:ℝ)^2 := by
  obtain ⟨idisc, bdisc⟩ := disc h x
  obtain ⟨it, bt⟩ := FlowTree.integrate (L := [x]) h.big le_rfl (by simp)
  rw [singleton, mul_one] at bt
  change (∫ z in p.domain, flowTree p [z,x]) ≤ treeCost at bt
  have fn := factor_one r.a
  have bn := h.bn
  let R := (r.a.R j:ℝ)
  have it' := it.const_mul (R^2)
  refine ⟨(idisc.add it').const_mul _, ?_⟩
  rw [singleton, mul_one, expense, ite_eq_left rfl]
  unfold first
  rw [integral_const_mul, integral_add idisc it', integral_const_mul]
  calc
    _ ≤ massFactor r j P * (factor r.a*r.B₀ j *
        (discCost r.a * R^2 + R^2 * treeCost)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add bdisc (mul_le_mul_of_nonneg_left bt (sq_nonneg R))) (by positivity)) h.mass_nn
    _ = P * chargeCount * factor r.a * (discCost r.a + treeCost) *
        (r.a.δ j * r.B₀ j * R^2) := by unfold massFactor; ring
    _ ≤ r.a.C * (r.a.δ j * r.B₀ j * R^2) :=
      mul_le_mul_of_nonneg_right h.pay.1
        (mul_nonneg (mul_nonneg h.dn (zero_le_one.trans bn)) (sq_nonneg _))
    _ = _ := by unfold R; ring

private lemma group_bound (h : Scale r j p P) (lo : 1 ≤ L.length) (hi : L.length ≤ 7)
    (ne : L.length ≠ 1) :
    IntegrableOn (fun z => group r j p z L) p.domain ∧
    massFactor r j P * (∫ z in p.domain, group r j p z L) ≤
      expense r j L.length * flowTree p L * (r.a.R j:ℝ)^2 := by
  obtain ⟨it, bt⟩ := FlowTree.integrate h.big lo hi
  have fn := factor_one r.a
  have bn := h.bn
  have dn := h.dn
  have hn := h.pn
  have cn := chargeCount_pos
  have tn := treeCost_pos
  have tr := FlowTree.pos p L
  have rn := h.rn
  let R := (r.a.R j:ℝ)
  let D := FlowTree.count * FlowTree.count
  let A := (factor r.a * r.B₀ j * R^8)^L.length
  have an : 0 ≤ A := by unfold A; positivity
  have one : 1 ≤ D := one_le_mul_of_one_le_of_one_le FlowTree.count_one FlowTree.count_one
  have eq : (fun z => group r j p z L) = fun z => A/D * flowTree p (z::L) := by
    funext z
    exact mul_div_right_comm _ _ _
  rw [eq]
  refine ⟨it.const_mul _, ?_⟩
  rw [integral_const_mul, expense, ite_eq_right ne, Run.grow]
  have cost : P * chargeCount * (factor r.a)^L.length * treeCost ≤ r.a.C :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ fn hi)
      (by positivity)) tn.le).trans h.pay.2
  let V := r.a.δ j * r.B₀ j ^ L.length * R^(8*L.length) * flowTree p L
  have vn : 0 ≤ V := by unfold V; positivity
  calc
    _ ≤ massFactor r j P * (A * (treeCost * flowTree p L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (div_le_self an one) bt
        (integral_nonneg fun _ => (FlowTree.pos _ _).le) an) h.mass_nn
    _ = P * chargeCount * (factor r.a)^L.length * treeCost * V := by
      unfold massFactor A V
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
    _ ≤ r.a.C * V := mul_le_mul_of_nonneg_right cost vn
    _ ≤ r.a.C * V * R^2 :=
      le_mul_of_one_le_right (mul_nonneg (le_trans (by positivity) cost) vn) (one_le_pow₀ rn)
    _ = _ := by unfold V R; ring

theorem Scale.price_bound (h : Scale r j p P) (lo : 1 ≤ L.length) (hi : L.length ≤ 7) :
    IntegrableOn (fun z => price r j p z L) p.domain ∧
    massFactor r j P * (∫ z in p.domain, price r j p z L) ≤
      expense r j L.length * flowTree p L * (r.a.R j:ℝ)^2 := by
  match L with
  | [] => simp at lo
  | [x] => exact first_bound h x
  | x::y::l => exact group_bound h lo hi (by simp)

end Orient.Evo.Flow.Source
