import Order.VolumeEnergyTelescope
import Orient.Evo.Low.Mixed

/-! Estimates for either period separately, and identities relating
the energy changes to comparisons in the common numbering. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Concrete Thin Swap.End Flow.Exponent

variable {r : Run} {j k : ℕ} {d : Disc} {p : Period} {t : ℝ} {z : Plane}
  {x : Args k} {σ : Fin k → Bits} {J I F : Finset (Fin k)} {A : Cloud} {o : Op k}

lemma factor_min (a : Params) : 8 ≤ Flow.factor a ∧ 32 * Flow.packing a ≤ Flow.factor a ∧
    16 * Flow.packing a * FlowTree.loss ≤ Flow.factor a := by
  have nn := Flow.packing_nn a
  have ln := FlowTree.loss_pos
  have c := FlowTree.count_one
  have b : 100 * (1 + Flow.packing a) ≤ Flow.factor a := by
    refine le_trans ?_ (Flow.factor_base a)
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100) (one_le_pow₀ c (n := 3))).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right ln.le))) (by positivity)
  refine ⟨by linarith,by linarith,?_⟩
  exact (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le c c)).trans
    (Flow.far_loss a)

def side (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (I J : Finset (Fin k)) (A : Cloud) (l : List (Op k)) :=
  diff p σ I J A (gas r) x l Finset.univ + diff p σ I J A (r.flow j t) x l Finset.univ

def change (d : Disc) (V : Correction) (x : Args k) (σ : Fin k → Bits)
    (I J : Finset (Fin k)) (A : Cloud) (l : List (Op k)) :=
  cmp d V x σ l J A - cmp d V x σ l I ∅

lemma side_sub (r : Run) (j : ℕ) (d : Disc) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (I J : Finset (Fin k)) (A : Cloud) (l : List (Op k)) :
    side r j d.p t x σ I J (down d.p A) l -
      side r j d.q t (d.e ∘ x) σ I J (down d.q (act d.e A)) l =
    change d (gas r) x σ I J A l + change d (r.flow j t) x σ I J A l := by
  have nil (p : Period) : down p ∅ = ∅ := by simp [down_rep]
  have emp : act d.e ∅ = ∅ := by simp [act]
  simp only [side,diff,change,cmp,emp,nil]
  ring

lemma value_eq (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (I J F : Finset (Fin k)) (A : Cloud) (T : Finset (Fin k)) :
    Flow.changeLog r j p t σ I J F A x T =
      side r j p t x σ (Flow.vertex I F T) (Flow.vertex J F T) A [] := by
  simp only [Flow.changeLog,side,diff,mixed,Flow.face,Finset.inter_univ,Finset.union_empty,
    ActionMeasure.energy,gas,gasEnergy]
  ring

lemma op_eq (b : Bounds r j p t) (hx : x ∈ SectorSpace.domain r p k)
    (reg : Flow.regional r j p z x σ I J A) (del : o.2 = none → o.1 ∈ F) :
    mixed [o] (Flow.changeLog r j p t σ I J F A) x Finset.univ =
      side r j p t x σ I J A [o] := by
  have h := (prepare b.sc.eta hx reg b.gs b.vs F).2 [o] (by simp)
    (by intro a ha; rw [List.mem_singleton.mp ha]; exact del) Finset.univ
  rw [show Flow.vertex (Finset.univ : Finset (Fin k)) F Finset.univ = Finset.univ by
    ext; simp [Flow.vertex]] at h
  exact h

private lemma single_legal (o : Op k) : Flow.legal [o] := by
  intro i l ne
  exact (ne (@Subsingleton.elim (Fin 1) _ i l)).elim

lemma side_bound (b : Bounds r j p t) (hx : x ∈ SectorSpace.domain r p k)
    (reg : Flow.regional r j p z x σ I J A) (o : Op k) :
    |side r j p t x σ I J A [o]| ≤ Flow.factor r.a * r.B₀ j := by
  have a := basic b.sc hx reg (single_legal o) (b.go 1 le_rfl (by decide)) Finset.univ
  have c := basic b.sc hx reg (single_legal o) (b.vo 1 le_rfl (by decide)) Finset.univ
  refine (abs_add_le _ _).trans ((add_le_add a c).trans ?_)
  have e : flowTree p (Flow.positions x [o]) = 1 := by
    change flowTree p [x o.1] = 1
    simp [flowTree,tree,Finset.filter_singleton]
  rw [e,mul_one]
  linarith only [mul_le_mul_of_nonneg_right (factor_min r.a).1 (zero_le_one.trans b.sc.base)]

private lemma pair_tree (p : Period) (z y : Plane) : flowTree p [z,y] = K6 p y z := by
  have idx : (fun i : Fin 2 => ((i,none) : Op 2)) = ![(0,none),(1,none)] := by
    funext i
    fin_cases i <;> rfl
  change tree p (fun i : Fin 2 => [z,y].get i) (fun i => (i,none)) = _
  rw [idx,Low.tree_two]
  rfl

lemma side_far (b : Bounds r j p t) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain r p k) (reg : Flow.regional r j p z x σ I J A)
    (far : nearRadius r.a j < sepDist p (x o.1) z) :
    |side r j p t x σ I J A [o]| ≤
      Flow.factor r.a * r.B₀ j * (r.a.R j:ℝ)^2 / (1+sepDist p (x o.1) z)^6 := by
  have out : ∀ a ∈ [o], Flow.outer r j p z x a.1 := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact far
  have a := far_difference b.sc hz hx reg (single_legal o) (by simp) out
    (b.go 2 (by decide) (by decide)) Finset.univ
  have c := far_difference b.sc hz hx reg (single_legal o) (by simp) out
    (b.vo 2 (by decide) (by decide)) Finset.univ
  refine (abs_add_le _ _).trans ((add_le_add a c).trans ?_)
  change farRate r j p z [x o.1] + farRate r j p z [x o.1] ≤ _
  rw [farRate,pair_tree,K6,div_eq_mul_inv,← add_mul,← add_mul,← add_mul]
  have bn := b.sc.base
  have nn : 0 ≤ ((1 + Thin.d p (x o.1) z)^6)⁻¹ :=
    inv_nonneg.mpr (Even.pow_nonneg (by decide : Even 6) _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)) nn
  linarith only [(factor_min r.a).2.2]

end Orient.Evo.Volume.Energy
