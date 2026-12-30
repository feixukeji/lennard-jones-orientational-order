import Orient.Evo.Series
import Orient.Evo.Timing
import Orient.Evo.Packing

/-! Exponentiating the increment turns the nonlinear forward equation into
one positive linear equation. The coefficient hypothesis here is purely
spatial: a bounded action on a Banach space of sector functions. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo
open Concrete

def weighted (r : Run) (j : ℕ) (p : Period) (z : Plane) (t : ℝ) (X : Cloud)
    (w : Cloud → ℝ) :=
  ∑ D ∈ X.powerset,
    let C := X \ D
    ∑' f : r.labels j C,
      integrate (r.a.topBit j + 1) p.domain fun A =>
        ENNReal.ofReal (|r.coeff j p z t C D f A id| *
          Real.exp (r.smooth j p (C ∪ A) - r.smooth j p X) * w (C ∪ A))

def action (r : Run) (j : ℕ) (p : Period) (t : ℝ) (X : Cloud) (w : Cloud → ℝ) :=
  (∫ z in p.domain, (weighted r j p z t X w).toReal) / (r.a.R j : ℝ)^2

variable {r : Run} {j : ℕ} {p : Period}

lemma conjugate {V : Correction} {w : Cloud → ℝ}
    (h : ∀ Y, 0 < w Y) (e : ∀ Y, V p Y = r.U j p Y + Real.log (w Y))
    (t : ℝ) (X : Cloud) :
    action r j p t X w = w X * rate r j p X t V := by
  have eq (z) : weighted r j p z t X w =
      ENNReal.ofReal (w X) * r.incoming j p z t X [] V := by
    unfold weighted Run.incoming
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    rw [← integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
    apply congrArg (integrate _ _)
    funext A
    simp only [Run.partials,Run.smooth,e]
    rw [← ENNReal.ofReal_mul (h X).le]
    apply congrArg ENNReal.ofReal
    generalize -r.a.β*p.energy r.a.w.m r.a.w.n (points ((X \ D) ∪ A)) = a
    generalize -r.a.β*p.energy r.a.w.m r.a.w.n (points X) = b
    let Y := X \ D ∪ A
    rw [show a+(r.U j p Y+Real.log (w Y))-(b+(r.U j p X+Real.log (w X))) =
      a+r.U j p Y-(b+r.U j p X)+Real.log (w Y)-Real.log (w X) by ring,
      Real.exp_sub _ (Real.log (w X)),Real.exp_add _ (Real.log (w Y)),
      Real.exp_log (h X),Real.exp_log (h Y)]
    have := (h X).ne'
    field_simp
    rfl
  simp only [action,rate,eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (h X).le,
    integral_const_mul,mul_div_assoc]

/-- `eval` may be extended by the evaluation at the empty cloud on invalid
sectors. On the positive cone the represented operator must agree with the
integral in (8.2), using only the initial smooth energy. -/
structure Representation (r : Run) (j : ℕ) (p : Period) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : Cloud → E →L[ℝ] ℝ
  one : E
  unit : ∀ X, eval X one = 1
  bounded : ∃ C : ℝ, ∀ X, r.sectorOK j p X → ‖eval X‖ ≤ C
  smooth : ∀ u : E, ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
    (∀ i l, i ≠ l → r.a.η < sepDist p (x i) (x l)) →
    (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
    ContDiffAt ℝ 7 (fun y => eval (Finset.univ.image fun i => (p.wrap (y i),σ i)) u) x
  B : ℝ → E →L[ℝ] E
  continuous : ContinuousOn B (Icc 0 1)
  apply : ∀ t ∈ Icc (0:ℝ) 1, ∀ u, (∀ X, 0 ≤ eval X u) → ∀ X,
    eval X (B t u) = action r j p t (if r.sectorOK j p X then X else ∅) (fun Y => eval Y u)

def Acts (r : Run) (j : ℕ) (p : Period) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
    Nonempty (Representation r j p E)

private def LocalSolution (r : Run) (j : ℕ) (p : Period) (F : ℝ → Cloud → ℝ) :=
  (∀ X, F 0 X = r.U j p X) ∧
  (∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK j p X → |F t X| ≤ C) ∧
  (∀ t ∈ Icc (0:ℝ) 1, ∀ k (x : Fin k → Plane) (σ : Fin k → Bits),
    (∀ i l, i ≠ l → r.a.η < sepDist p (x i) (x l)) →
    (∀ i, ∀ b ∈ σ i, b ≤ r.a.topBit j) →
    ContDiffAt ℝ 7 (fun y => F t (Finset.univ.image fun i => (p.wrap (y i),σ i))) x) ∧
  ∀ t ∈ Icc (0:ℝ) 1, ∀ X, r.sectorOK j p X → ∀ W : Correction, (∀ Y, W p Y = F t Y) →
    HasDerivWithinAt (fun u => F u X) (rate r j p X t W) (Icc 0 1) t

private lemma local_solution (a : Acts r j p) (input : r.Input j)
    (hp : r.a.minL j ≤ p.L) (η : 0 < r.a.η) : ∃ F, LocalSolution r j p F := by
  obtain ⟨E,_,_,_,⟨T⟩⟩ := a
  have pos (t) (ht : t ∈ Icc (0:ℝ) 1) (u) (h : ∀ X, 0 ≤ T.eval X u) (X) :
      0 ≤ T.eval X (T.B t u) := by
    rw [T.apply t ht u h X]
    exact div_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg) (sq_nonneg _)
  obtain ⟨u,h₀,cont,g⟩ := positive_evolution T.eval T.unit T.continuous pos
  let w := fun t X => T.eval X (u t)
  have b (t) (ht : t ∈ Icc (0:ℝ) 1) (X) : 1 ≤ w t X := (g t ht).1 X
  have z (t) (ht : t ∈ Icc (0:ℝ) 1) (X) : 0 < w t X := zero_lt_one.trans_le (b t ht X)
  let F := fun t X => r.U j p X + Real.log (w t X)
  obtain ⟨reg,_,op⟩ := input.1 j le_rfl
  refine ⟨F,by simp [F,w,h₀,T.unit],?_,?_,?_⟩
  · obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
    obtain ⟨M,m⟩ := T.bounded
    obtain ⟨N,n₀,n⟩ := card_bound p η
    have o : opBound r.a.η (r.a.minL j) (r.U j) 1 (r.a.budget j) false := by
      rintro (_|q) hq
      · contradiction
      exact op 1 le_rfl (by decide) q hq
    refine ⟨N * |r.a.budget j| + |M| * K,fun t ht X hx => ?_⟩
    have d := fun x h => (hx.2 x h).1
    have h := correction_bound hp o (reg.1 p) hx.1 d
    apply (abs_add_le _ _).trans
    apply add_le_add
    · exact h.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (n X hx.1 d) (abs_nonneg _)))
    rw [abs_of_nonneg (Real.log_nonneg (b t ht X))]
    have l : w t X ≤ |M| * K := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ((T.eval X).le_opNorm _).trans (mul_le_mul
        ((m X hx).trans (le_abs_self _)) (hK t ht) (norm_nonneg _) (abs_nonneg _))
    linarith [Real.log_le_sub_one_of_pos (z t ht X)]
  · intro t ht k x σ hs hσ
    have u₀ := reg.2.2 p (by intro q e; cases e; exact hp) k x σ hs
    exact u₀.add ((T.smooth (u t) k x σ hs hσ).log (z t ht _).ne')
  intro t ht X hx W hw
  have d := (T.eval X).hasFDerivAt.comp_hasDerivWithinAt t (g t ht).2
  have act := T.apply t ht (u t) (fun Y => (z t ht Y).le) X
  rw [ite_eq_left hx,conjugate (V := W) (z t ht) hw] at act
  have l := (d.log (z t ht X).ne').const_add (r.U j p X)
  rw [act,show (T.eval X ∘ u) t = w t X from rfl,mul_div_cancel_left₀ _ (z t ht X).ne'] at l
  exact l

theorem exists_solution (input : r.Input j) (lo : r.a.minL j ≤ r.a.radius j)
    (η : 0 < r.a.η) (acts : ∀ p : Period, r.a.radius j ≤ p.L → Acts r j p) :
    ∃ V, solves r j V := by
  have ex (p : Period) (hp : r.a.radius j ≤ p.L) :=
    local_solution (acts p hp) input (lo.trans hp) η
  choose! f hf using ex
  let V : ℝ → Correction := fun t q X => match q with
    | none => r.U j none X
    | some p => if r.a.radius j ≤ p.L then f p t X else r.U j p X
  have e (p : Period) (hp : r.a.radius j ≤ p.L) (t X) : V t p X = f p t X := by simp [V,hp]
  refine ⟨V,?_,fun p hp => ?_⟩
  · funext q X
    cases q with
    | none => rfl
    | some p =>
      by_cases h : r.a.radius j ≤ p.L
      · exact (e _ h _ _).trans ((hf _ h).1 X)
      simp [V,h]
  obtain ⟨_,⟨M,b⟩,s,d⟩ := hf p hp
  refine ⟨⟨M,fun t ht X hx => by rw [e _ hp]; exact b t ht X hx⟩,?_,?_⟩
  · intro t ht k x σ hx hσ
    simp only [sector,e _ hp,rep]
    exact s t ht k x σ hx hσ
  intro t ht X hx
  simp only [e _ hp]
  exact d t ht X hx _ (e _ hp _)

theorem propagation_of_action (h : Uniform D fun r _ =>
    ∀ j, r.Input j → r.Spaced j → Gates r j → r.Four j → r.Inflow j →
      (∀ p : Period, r.a.radius j ≤ p.L → Acts r j p) ∧
      (solves r j (r.flow j) → ∀ t ∈ Icc (0:ℝ) 1, FiniteBounds r j (r.flow j t))) :
    Propagation D := by
  apply propagation_of_finite
  intro w
  filter_upwards [h w,minL_le w] with a f l
  intro ha v c U hu j input sp g four hi
  obtain ⟨act,b⟩ := f ha v c U hu j input sp g four hi
  have ex := exists_solution input (l j) v.2.2.1 act
  exact ⟨ex,b (flow_solves ex)⟩

end Orient.Evo
