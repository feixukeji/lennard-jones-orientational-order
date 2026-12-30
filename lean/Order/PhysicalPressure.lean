import Order.WallExpectation
import Order.RecordAEM

/-! The actual entropy cost after centring. All regularizations and all
positive masses are allowed with the same error. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {Q : Measure b.Space} {p : Period} {r : Run} {j : ℕ}
  {B : Book} {γ H : ℝ}

def sitePart (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :=
  let l := r.spacing j
  let Y := b.placed p y
  let Z := r.site (r.zeroBit j)
  (-r.a.β)*p.energy r.a.w.m r.a.w.n (points Y) + b.free*(Z l - log r.a.β) +
    stress l (covered p l r.a.analytic Y b.K) b.free Z

def defects (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :=
  deviation p (r.spacing j) r.a.analytic (b.placed p y) + b.depth p (r.spacing j) y

lemma fixed_le (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :
    deviation p (r.spacing j) r.a.analytic (b.placed p y) + b.fixed ≤ defects r j p b y :=
  add_le_add le_rfl (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))

lemma static_payment (hc : 0 < r.a.C) {y : b.Space}
    (est : |staticError r j p b y| ≤ r.a.C/3*
      (deviation p (r.spacing j) r.a.analytic (b.placed p y) + b.fixed)) :
    r.smooth j p (b.placed p y) + r.a.C/6*b.fixed - b.free*log r.a.β ≤
      sitePart r j p b y + r.a.C/2*defects r j p b y := by
  have d : 0 ≤ deviation p (r.spacing j) r.a.analytic (b.placed p y) :=
    sum_nonneg fun _ _ => by split <;> positivity
  have h := (abs_le.mp est).2
  unfold staticError at h
  unfold Run.smooth sitePart
  dsimp only at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left (fixed_le r j p b y) hc.le,mul_nonneg hc.le d]

lemma fibre_meas (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (inp : r.Input j) (sp : r.Spaced j) (av : Available r.a)
    (num : Numeric r.a) (val : r.a.Valid) (m : Margin r.a (r.spacing j)) :
    AEStronglyMeasurable (fun x => r.smooth j p (b.placed p x)) Q := by
  obtain ⟨X,hX,eq⟩ := piece
  change B.encode γ j p X = b at eq
  have h := (enc γ lo hi p).2 X hX
  rw [eq] at h
  obtain ⟨_,_,_,_,_,card,_,_,_,mean⟩ := h
  refine record_meas m.eta (period_size num val sp hX.1 m).2.2.le
    (minL_le av sp hX.1) inp (onP.2.2.mono fun x hx => ?_)
  have d := mean (Measure.dirac x) (Root.on_dirac hx)
  simp only [integral_dirac] at d
  exact ⟨d.1,d.2.1.trans card.symm⟩

set_option maxHeartbeats 1000000 in
theorem physical_pressure (w : Window) :
    ∃ R T c C : ℝ, 1 ≤ R ∧ 1 ≤ T ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let r := D.run a U
      let B := D.book a U
      ∀ j, r.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q H,
      b.lift ∈ B.piece r γ j p b → OnPiece B r γ j p b Q → Entropy (b := b) Q H →
      let y := ∫ x, x ∂Q
      let L := B.walls r j p b y
      ∃ (G : Net b p y (r.spacing j) a.analytic) (n : ℕ) (v : Copies b),
        8*2^n ≤ p.L ∧ p.L ≤ 16*2^n ∧ Root.LiftChoice p b y v (2^n) ∧
        (∀ phys, G.bounds phys c C (G.smoothEnergy phys a (r.U j) R T v n)) ∧
        ∀ (A : Frames b) (W : WallList b L A a.β Q),
          ∀ skip : Finset (Fin L.length), (∫⁻ x, paid b L skip x ∂Q) ≠ ⊤ →
          ∀ h : ℕ, let K := regularized (G.smoothEnergy true a (r.U j) R T v n) W skip h
          Nonempty (MassPath K) ∧ ∀ path : MassPath K, ∀ t > 0,
            H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - (∫⁻ x, paid b L skip x ∂Q).toReal ≤
              sitePart r j p b y + a.C/2*defects r j p b y + path.logZ t +
                t*fieldMoment (inputLaw b A a.β Q) := by
  obtain ⟨R,T,c,C,hr,ht,hc,hC,extension⟩ := convex_extension w
  refine ⟨R,T,c,C,hr,ht,hc,hC,?_⟩
  filter_upwards [extension,static_stress w,free_uniform w,lemma42 w,available w,FinVol.domains w]
    with a ext stress free code av dom
  intro num val cold U hu r B j inp γ lo hi p b Q H piece onP ent y L
  obtain ⟨G,n,v,lower,upper,choice,bound,agree⟩ :=
    ext num val cold U hu j inp γ lo hi p b Q piece onP
  refine ⟨G,n,v,lower,upper,choice,bound,fun A W => ?_⟩
  have sp : r.Spaced j := (free num val cold U hu j inp).2
  have enc : Encoding r j B := code num val cold U hu j sp
  have mem : r.spacing j ∈ spacings a := Set.mem_image_of_mem _ (sp.1 j le_rfl).1
  have mar := dom.margin _ (dom.extend mem)
  have meas := fibre_meas enc lo hi piece onP inp sp av num val mar
  obtain ⟨D₀,hD⟩ := piece_bounded enc lo hi piece onP
  have := onP.1
  have static := static_payment cold.2.1 (stress num val cold U hu j inp γ lo hi p b Q piece onP)
  have beta : 0 < a.β := mar.beta
  obtain ⟨input,zero⟩ := input_entropy enc lo hi piece onP ent A beta
  intro skip finite h K
  refine ⟨physical_path (bound true) hc hC W skip h,?_⟩
  intro path t pos
  obtain ⟨int,cost⟩ := input_expectation W skip h onP.2.1 hD (bound true).1.continuous
    meas (G.linear a (r.U j) v n) (onP.2.2.mono agree) finite
  have vari := input_pressure W skip h input zero path pos int
  change H + b.free*log a.β ≤ (∫ v, K v ∂inputLaw b A a.β Q) +
    t*fieldMoment (inputLaw b A a.β Q) + path.logZ t at vari
  change (∫ v, K v ∂inputLaw b A a.β Q) + (∫ x, r.smooth j p (b.placed p x) ∂Q) -
    _ ≤ r.smooth j p (b.placed p y) + a.C/6*b.fixed at cost
  change r.smooth j p (b.placed p y) + a.C/6*b.fixed - b.free*log a.β ≤
    sitePart r j p b y + a.C/2*defects r j p b y at static
  linarith only [static,cost,vari]

end Orient.Vib.Pinned
