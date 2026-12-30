import Order.PhysicalFamily

/-! Both centred laws for the actual fibre. The deletion set is
transferred by the equivalence of indexed tests. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete FinVol

set_option maxHeartbeats 1800000 in
theorem paired_pressure (w : Window) :
    ∃ R T c C : ℝ, 1 ≤ R ∧ 1 ≤ T ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := D.run a U
      let B := D.book a U
      ∀ j, r.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q H,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q → Entropy (b := b) Q H →
      let y := ∫ x, x ∂Q
      let l := r.spacing j
      let L := B.walls r j p b y
      let I := testsAt r j p b y
      ∃ (G : Net b p y l a.analytic) (n : ℕ) (v : Copies b),
        8*2^n ≤ p.L ∧ p.L ≤ 16*2^n ∧ Root.LiftChoice p b y v (2^n) ∧
        (∀ phys, G.bounds phys c C (G.smoothEnergy phys a (r.U j) R T v n)) ∧
        ∀ skip : Finset (Fin L.length), (∫⁻ x, paid b L skip x ∂Q) ≠ ⊤ →
        ∃ J ⊆ I, J.card = skip.card ∧ ∀ A : Frames b, ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
          let K := G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k I
          let K' := G.physicalEnergy (G.smoothEnergy true a (r.U j) R T v n) A a k (I \ J)
          Nonempty (MassPath K) ∧ Nonempty (MassPath K') ∧
          ∀ (P : MassPath K) (P' : MassPath K') t, 0 < t → t ≤ startMass (a.M j) →
            H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal ≤
              sitePart r j p b y + b.free*vibratingPart r j + a.C/2*defects r j p b y +
              a.C/8*b.depth p l y + a.logErr j + (P'.logZ t - P.logZ t) +
              t*fieldMoment (inputLaw b A a.β Q) + ε := by
  obtain ⟨R,T,c,C,hr,ht,hc,hC,phys⟩ := physical_pressure w
  refine ⟨R,T,c,C,hr,ht,hc,hC,?_⟩
  filter_upwards [phys,graph_pressure hc hC R T w,wall_order w] with a actual graph order
  intro num val cold U hu r B j inp γ lo hi p b Q H piece onP ent y l L I
  obtain ⟨G,n,v,lower,upper,choice,bounds,h⟩ := actual num val cold U hu j inp γ lo hi
    p b Q H piece onP ent
  obtain ⟨e,matchFee⟩ := order num val cold U hu j inp γ lo hi p b Q piece onP G
  refine ⟨G,n,v,lower,upper,choice,bounds,?_⟩
  intro skip finite
  obtain ⟨sub,eq,_⟩ := Net.omit_spec e skip
  refine ⟨_,sub,eq,?_⟩
  intro A ε he
  have hb : 0 < a.b := val.2.2.2.2.2.2.2.1
  have hβ := cold.1
  have inner := graph num val cold U hu j inp γ lo hi p b Q piece onP G n v upper
    (bounds false) ε he
  filter_upwards [inner] with k hk
  intro K K'
  let upperBound (V : InputVec b → ℝ) := Nonempty (MassPath V) ∧
    ∀ path : MassPath V, ∀ t > 0,
      H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal ≤
        sitePart r j p b y + a.C/2*defects r j p b y + path.logZ t +
        t*fieldMoment (inputLaw b A a.β Q)
  have out : upperBound K' := by
    unfold K'
    rw [← G.regularized_eq (a := a) (Q := Q) _ A hb hβ rfl e matchFee skip k]
    exact h A _ skip finite k
  refine ⟨hk.1,out.1,fun P P' t pos small => ?_⟩
  have left := out.2 P' t pos
  have right : P.logZ t ≤ b.free*vibratingPart r j + a.C/8*b.depth p l y + a.logErr j + ε :=
    hk.2 P t pos small
  linarith only [left,right]

end Orient.Vib.Pinned
