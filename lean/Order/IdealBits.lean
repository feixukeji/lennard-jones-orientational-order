import Order.IdealGate

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

theorem ideal_bits {u : Field (r.a.M j)} {y : Field (r.a.M j)}
    (fin : cost r j u ≠ ⊤) (card : (physical p y).card = r.a.M j ^ 2)
    (gate : ∀ i : Index r j, ∀ k ≤ r.a.topBit j, r.gate p (physical p y) (p.wrap (y i)) k = 1)
    (perm : ∀ i k, k ≤ r.a.topBit j → r.gate p (physical p y) (p.wrap (y i)) k ≠ 0 →
      (r.args p (physical p y) (p.wrap (y i)) k).Perm (Rows r j u i k)) :
    r.bits j p (physical p y) (physical p y) = exp (-(cost r j u).toReal) := by
  let X := physical p y
  let F := fun i => (p.wrap (y i),(∅:Bits))
  have inj : InjOn F ↑(Finset.univ : Finset (Index r j)) := by
    apply Finset.card_image_iff.mp
    simpa [Index,pow_two,F,physical] using card
  have f (i : Index r j) (_ : i ∈ Finset.univ) :
      (∑ k ∈ Finset.range (r.a.topBit j+1), ((Rows r j u i k).map wall).sum) ≠ ⊤ :=
    fun h => fin (ENNReal.sum_eq_top.mpr ⟨i,Finset.mem_univ _,h⟩)
  rw [cost,ENNReal.toReal_sum f,← Finset.sum_neg_distrib,Real.exp_sum,Run.bits,
    show physical p y = Finset.univ.image F from rfl,Finset.prod_image inj]
  refine Finset.prod_congr rfl fun i hi => ?_
  have t (k) (hk : k ∈ Finset.range (r.a.topBit j+1)) :
      ((Rows r j u i k).map wall).sum ≠ ⊤ :=
    fun h => f i hi (ENNReal.sum_eq_top.mpr ⟨k,hk,h⟩)
  rw [ENNReal.toReal_sum t,← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk => ?_
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change r.bit p X (p.wrap (y i),∅) k = _
  have on : r.gate p X (p.wrap (y i)) k = 1 := gate i k h
  simp only [Run.bit,Finset.notMem_empty,↓reduceIte,on,one_mul,
    sub_sub_cancel,Run.survival]
  exact ((perm i k h (on.trans_ne one_ne_zero)).map wallWeight).prod_eq.trans (wall_exp _ (t k hk))

lemma seam_support [NeZero (r.a.M j)]
    (v : r.a.Valid) (c : r.a.Cold) (sm : Small r.a) (s : r.Spaced j) (ref : r.reference j p)
    {u : Field (r.a.M j)} (h : Edges u (810*(r.a.b*Real.sqrt r.a.β))) (x : Plane) :
    let X := physical p (placeField r j p u x)
    separated p r.a.η X ∧ hardFactor r.a.η p X = 1 ∧ X.card = (r.a.M j)^2 := by
  have η := v.2.2.1
  have b := v.2.2.2.2.2.2.2.1
  have l : 16*r.a.η ≤ r.spacing j := sm.2.2 _ (s.1 _ le_rfl).1
  let B := 810 * (r.a.b * Real.sqrt r.a.β)
  have Bn : 0 ≤ B := by unfold B; positivity
  have Bsm : B ≤ Real.sqrt r.a.β * (r.a.η/3) := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right sm.2.1 (Real.sqrt_nonneg r.a.β),
      mul_nonneg b.le (Real.sqrt_nonneg r.a.β)]
  obtain ⟨sep,hard,card⟩ := placed (p := p) (placeField r j p u x) η fun i k n =>
    wrap_dist p (delta_lower ref c.1 η (by linarith) h Bn Bsm x n)
  exact ⟨sep,hard,by simpa [Index,pow_two] using card⟩

end Orient.Evo.Low
