import Orient.Evo.Dyn.Push

noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

def JointJump (G : Plane → Cloud → Cloud → Cloud → ℝ≥0∞) :=
  ∀ (α : Type) [MeasurableSpace α] {z : α → Plane} {C A D : α → Cloud},
    Measurable z → Many C → Many A → Many D → Measurable fun i => G (z i) (C i) (A i) (D i)

def dispatched (k : ℕ) (p : Period) (G : Plane → Cloud → Cloud → Cloud → ℝ≥0∞)
    (z : Plane) (X : Cloud) :=
  ∑ A ∈ X.powerset, integrate k p.domain (G z (X \ A) A)

def received (k : ℕ) (p : Period) (G : Plane → Cloud → Cloud → Cloud → ℝ≥0∞)
    (z : Plane) (X : Cloud) :=
  ∑ D ∈ X.powerset, integrate k p.domain fun A => G z (X \ D) A D

variable {G : Plane → Cloud → Cloud → Cloud → ℝ≥0∞}

private lemma JointJump.reverse (h : JointJump G) :
    JointJump (fun z C D A => G z C A D) :=
  fun _ _ _ _ _ _ mz mc md ma => h _ mz mc ma md

private lemma JointJump.marginal (h : JointJump G) (k : ℕ) (p : Period)
    {α : Type} [MeasurableSpace α] {z : α → Plane} {C A : α → Cloud}
    (mz : Measurable z) (mc : Many C) (ma : Many A) :
    Measurable fun i => integrate k p.domain (G (z i) (C i) (A i)) := by
  refine labelled_lintegral (B := fun _ : α => p.domain) (measurable_snd p.domain_measurable)
    k (fun i => G (z i) (C i) (A i)) ?_
  intro δ _ g mg D md
  exact h _ (mz.comp mg) (mc.comp mg) (ma.comp mg) md

private lemma JointJump.dispatched_joint (h : JointJump G) (k : ℕ) (p : Period)
    (α : Type) [MeasurableSpace α] {z : α → Plane} {X : α → Cloud}
    (mz : Measurable z) (mx : Many X) :
    Measurable fun i => dispatched k p G (z i) (X i) :=
  mx.powersum fun _ _ _ mg _ ma => h.marginal k p (mz.comp mg) ((mx.comp mg).diff ma) ma

theorem JointJump.received_meas (h : JointJump G) (k : ℕ) (p : Period) (X : Cloud) :
    Measurable fun z => received k p G z X := by
  exact h.reverse.dispatched_joint k p Plane measurable_id (Many.const X)

private lemma JointJump.split (h : JointJump G) (k : ℕ) (p : Period) (z : Plane) :
    integrate k p.domain (dispatched k p G z) =
      integrate k p.domain (fun C => integrate k p.domain fun A =>
        integrate k p.domain (G z C A)) := by
  refine integrate_split (F := fun C A => integrate k p.domain (G z C A)) ?_ p.domain
  intro ι κ _ _ v w
  exact h.marginal k p (measurable_const (a := z))
    (many_marks measurable_fst v) (many_marks measurable_snd w)

private lemma JointJump.iterated (h : JointJump G) (k : ℕ) (p : Period) (z : Plane) (C : Cloud) :
    integrate k p.domain (fun A => integrate k p.domain (G z C A)) =
      ∫⁻ a, ∫⁻ d, G z C (draw a) (draw d) ∂refMeasure k p.domain ∂refMeasure k p.domain := by
  have outer : Borel (fun A => integrate k p.domain (G z C A)) :=
    fun _ _ _ ma => h.marginal k p (measurable_const (a := z)) (Many.const C) ma
  have inner (A : Cloud) : Borel (G z C A) :=
    fun _ _ _ md => h _ (measurable_const (a := z)) (Many.const C) (Many.const A) md
  rw [← reference_apply outer]
  exact lintegral_congr fun a => (reference_apply (inner (draw a)) k p.domain).symm

theorem JointJump.balance (h : JointJump G) (k : ℕ) (p : Period) :
    integrate k p.domain (fun X => ∫⁻ z in p.domain, dispatched k p G z X) =
      integrate k p.domain (fun X => ∫⁻ z in p.domain, received k p G z X) := by
  rw [← reference_comm k p.domain (f := dispatched k p G) (h.dispatched_joint k p),
    ← reference_comm k p.domain (f := received k p G) (h.reverse.dispatched_joint k p)]
  refine lintegral_congr fun z => (h.split k p z).trans (Eq.trans ?_ (h.reverse.split k p z).symm)
  refine congrArg (integrate k p.domain) (funext fun C => ?_)
  refine (h.iterated k p z C).trans (Eq.trans ?_ (h.reverse.iterated k p z C).symm)
  exact lintegral_lintegral_swap (f := fun a d : Sample k => G z C (draw a) (draw d))
    (h _ (measurable_const (a := z)) (Many.const C)
      (draw_many.comp measurable_fst) (draw_many.comp measurable_snd)).aemeasurable

end Orient.Evo.Dyn
