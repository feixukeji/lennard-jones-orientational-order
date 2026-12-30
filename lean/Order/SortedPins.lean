import Order.Coding
import Order.BoxVolume

noncomputable section
open LJ Real MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Rec
open Fibre

def pinRegion (p : Period) (M k : ℕ) (K : Finset Plane) : Set (Fin k → Plane) :=
  {x | StrictMono (pinKey p M ∘ x) ∧ ∀ i, ∃ y ∈ K, ‖x i-y‖ ≤ 2}

lemma pinRegion_meas (p : Period) (M k : ℕ) (K : Finset Plane) :
    MeasurableSet (pinRegion p M k K) := by
  have ordered : Event fun x : Fin k → Plane => StrictMono (pinKey p M ∘ x) := by
    change Event fun x : Fin k → Plane =>
      ∀ i j : Fin k, i < j → pinKey p M (x i) < pinKey p M (x j)
    exact Event.all fun i => Event.all fun j => (Event.const _).imp
      (pinKey_lt p M (measurable_pi_apply i) (measurable_pi_apply j))
  have near (i : Fin k) : Event fun x : Fin k → Plane => ∃ y ∈ K, ‖x i-y‖ ≤ 2 := by
    have coord : Measurable (fun x : Fin k → Plane => x i) := measurable_pi_apply i
    have close (y : Plane) : Event fun x : Fin k → Plane => ‖x i-y‖ ≤ 2 :=
      measurableSet_le (coord.sub_const y).norm measurable_const
    have h : Event fun x : Fin k → Plane => ∃ y : ↥K, ‖x i-y.val‖ ≤ 2 :=
      Event.ex fun y => close y.val
    exact h.cong fun x => by simp [Subtype.exists]
  exact ordered.and (Event.all near)

theorem sorted_pins (p : Period) (M k : ℕ) (K : Finset Plane) (hk : K.card = k) :
    volume (pinRegion p M k K) ≤ ENNReal.ofReal (exp (16*k)) := by
  let U := ⋃ y ∈ K, Metric.closedBall y 2
  have area : volume U ≤ ENNReal.ofReal (16*k) := by
    refine (measure_biUnion_finset_le K (fun y => Metric.closedBall y 2)).trans ?_
    simp only [EuclideanSpace.volume_closedBall_fin_two,Finset.sum_const,hk,nsmul_eq_mul]
    rw [← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_four]) (Nat.cast_nonneg _)
  let perm (σ : Equiv.Perm (Fin k)) (x : Fin k → Plane) := fun i => x (σ i)
  have mp (σ) : MeasurePreserving (perm σ) volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin k => Plane) σ.symm using 1
    funext x i
    simp [perm,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  let A (σ) := perm σ ⁻¹' pinRegion p M k K
  have meas := pinRegion_meas p M k K
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro σ τ ne
    refine Set.disjoint_left.mpr fun x hs ht => ne ?_
    have mono : StrictMono (fun i => τ.symm (σ i)) := by
      intro i j lt
      apply ht.1.lt_iff_lt.mp
      change pinKey p M (x (τ (τ.symm (σ i)))) < pinKey p M (x (τ (τ.symm (σ j))))
      rw [τ.apply_symm_apply,τ.apply_symm_apply]
      exact hs.1 lt
    exact Equiv.ext fun i => τ.symm_apply_eq.mp (congrFun mono.eq_id i)
  have sub : (⋃ σ, A σ) ⊆ univ.pi (fun _ : Fin k => U) := by
    intro x hx i _
    obtain ⟨σ,hσ⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,dist⟩ := hσ.2 (σ.symm i)
    refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
    simpa only [Metric.mem_closedBall,dist_eq_norm,perm,Equiv.apply_symm_apply] using dist
  have equal (σ) : volume (A σ) = volume (pinRegion p M k K) :=
    (mp σ).measure_preimage meas.nullMeasurableSet
  have total := measure_mono (μ := volume) sub
  rw [measure_iUnion disj (fun σ => (mp σ).measurable meas),tsum_fintype,volume_pi_pi] at total
  simp only [equal,Finset.sum_const,Finset.prod_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul] at total
  have pos : 0 < (k.factorial:ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos k
  apply (ENNReal.mul_le_mul_iff_right pos.ne' (by finiteness)).mp
  refine total.trans ((pow_le_pow_left₀ (bot_le : 0 ≤ volume U) area k).trans ?_)
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' (by positivity)).mp
    (Real.pow_div_factorial_le_exp (16*k) (by positivity) k))

end Orient.Rec
