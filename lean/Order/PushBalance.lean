import Order.PushFormula
import Order.PushRate

noncomputable section
open LJ Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {t : ℝ} {f : Fn}
  {X : Cloud}

theorem dispatched_eq (h : Stage (run a U) j p) (ht : t ∈ unitTime) (m : Borel f)
    (z : Plane) (X : Cloud) :
    let r := run a U
    dispatched (a.topBit j+1) p (jumpDensity r j p t f) z X =
      ENNReal.ofReal (a.κ*a.β) * current r j p t X * sent r j p f z X := by
  intro r
  rw [dispatched,sent,Finset.mul_sum]
  refine Finset.sum_congr rfl fun A ma => ?_
  have e := outgoing_moves h ht m z (X \ A) A
  rwa [Finset.sdiff_union_of_subset (Finset.mem_powerset.mp ma)] at e

theorem received_eq (h : Stage (run a U) j p) (ht : t ∈ unitTime) (m : Nice (run a U) j p f)
    (prot : Swap.Protected (run a U) j p) (tag : ∀ x ∈ X, x.1 ∈ p.domain ∧ ∀ i ∈ x.2, i ≤ a.topBit j)
    (z : Plane) :
    let r := run a U
    received (a.topBit j+1) p (jumpDensity r j p t f) z X =
      current r j p t X * f X * r.incoming j p z t X [] (r.flow j t) := by
  intro r
  rw [received,Run.incoming,Finset.mul_sum]
  refine Finset.sum_congr rfl fun D md => ?_
  let C := X \ D
  have eq : C ∪ D = X := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp md)
  have tag' : ∀ x ∈ C ∪ D, x.1 ∈ p.domain ∧ ∀ i ∈ x.2, i ≤ a.topBit j := by rwa [eq]
  refine (h.by_label ht m.meas (z := z) (C := C) (X := id) (Y := fun _ => D)
    (fun _ _ _ g => g) (fun _ _ _ _ => Many.const D)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← integrate_const_mul _ _ _ _ (nice_finite m X t)]
  apply integral_congr
  intro A _ bits
  have b := jump_identity h prot tag' bits v t f z
  dsimp only [incomingTerm] at b
  rw [eq] at b
  exact b

private lemma scale_intensity {r : Run} (_s : Stage r j p) (hr : 0 < r.a.R j) :
    ENNReal.ofReal ((r.a.R j:ℝ)^2) * ENNReal.ofReal (intensity r j p) * (ENNReal.ofReal p.area)⁻¹ =
      ENNReal.ofReal (r.a.κ*r.a.β) := by
  rw [← ENNReal.ofReal_inv_of_pos p.area_pos,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul' (inv_nonneg.mpr p.area_pos.le)]
  apply congrArg ENNReal.ofReal
  unfold intensity
  have := p.area_pos
  field_simp

private lemma push_integrals {r : Run} (h : Stage r j p) (hr : 0 < r.a.R j)
    (inf : r.Inflow j) (hc : Central r j p) (m : Nice r j p f) (ht : t ∈ unitTime)
    {G : Plane → Cloud → Cloud → Cloud → ℝ≥0∞} (joint : JointJump G)
    (send : ∀ z X, dispatched (r.a.topBit j+1) p G z X =
      ENNReal.ofReal (r.a.κ*r.a.β) * current r j p t X * sent r j p f z X)
    (recv : ∀ X, (∀ x ∈ X, x.1 ∈ p.domain ∧ ∀ i ∈ x.2, i ≤ r.a.topBit j) → ∀ z,
      received (r.a.topBit j+1) p G z X = current r j p t X * f X *
        r.incoming j p z t X [] (r.flow j t)) :
    ENNReal.ofReal (intensity r j p) * instant r j p (gain r j p f) t =
      instant r j p (fun X => arriving r j p t X * f X) t := by
  let k := r.a.topBit j+1
  let d := ENNReal.ofReal ((r.a.R j:ℝ)^2)
  let freq := ENNReal.ofReal (intensity r j p)
  let b := ENNReal.ofReal (r.a.κ*r.a.β)
  have scale : d * freq * (ENNReal.ofReal p.area)⁻¹ = b := scale_intensity h hr
  have fin : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have nz : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (r.a.R j:ℝ)^2)).ne'
  apply (ENNReal.mul_right_inj nz fin).mp
  refine Eq.trans ?_ ((joint.balance k p).trans ?_)
  · change d * (freq * integrate k p.domain (fun X => current r j p t X * gain r j p f X)) = _
    rw [← mul_assoc,← integrate_const_mul _ _ _ _ (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top)]
    apply integral_congr
    intro X _ _
    have eq (z) : dispatched k p G z X = b * current r j p t X * sent r j p f z X :=
      send z X
    simp only [eq,gain]
    unfold b freq at scale
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cur_ne_top _ _ _ _ _)),
      ← scale]
    ring
  change _ = d * integrate k p.domain (fun X => current r j p t X * (arriving r j p t X * f X))
  rw [← integrate_const_mul _ _ _ _ fin]
  apply integral_congr
  intro X dom tags
  have tag (x) (hx : x ∈ X) := And.intro (dom x hx)
    (show ∀ i ∈ x.2, i ≤ r.a.topBit j from fun i hi => Nat.le_of_lt_succ (tags x hx i hi))
  have eq (z) : received k p G z X = current r j p t X * f X *
      r.incoming j p z t X [] (r.flow j t) := recv X tag z
  have meas := joint.received_meas k p X
  change (∫⁻ z in p.domain, received k p G z X) = _
  simp only [eq] at meas ⊢
  by_cases ok : r.sectorOK j p X
  · rw [receiving_rate h inf hc hr ht ok (nice_finite m X t) meas]
    exact congrArg (d * ·) (by ring)
  simp [current,ok]

theorem push (h : Stage (run a U) j p) (hr : 0 < a.R j)
    (inf : (run a U).Inflow j) (prot : Swap.Protected (run a U) j p) :
    Push (run a U) j p := by
  intro f m t ht
  exact push_integrals h hr inf (central a U j p) m ht (h.joint_jump ht m.meas)
    (dispatched_eq h ht m.meas) (fun _ tag => received_eq h ht m prot tag)

end Orient.Evo.Dyn
