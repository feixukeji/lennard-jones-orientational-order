import Orient.Swap.Str.Gibbs

/-! §7.5. Perform both transports at each level and cancel the intermediate
law. Only the *last* old periodic output is estimated by counting. -/
noncomputable section
open MeasureTheory Set Orient.Concrete
open scoped ENNReal
namespace Orient.Swap.Str

variable {V W : Finset Lattice} {M c E Z : ℝ} {L : Laws V M} {I : Laws W M}
  {S : Slice L} {T : Pass S} {J : Plan S} {zo zn ot : ℝ≥0∞}

/-- `rate` multiplies the strip metric, `tail` includes the two-end
approximation as well as the long distance and endpoint errors. -/
def Price (T : Pass S) (J : Plan S) (c E : ℝ) :=
  ∃ rate tail, 0 ≤ rate ∧ T.Energy J rate tail ∧
    rate*S.factor ≤ c/8 ∧ rate*S.base + tail + 3*Real.log 2/2 ≤ E/2

lemma paid (p : Price T J c E) :
    ∃ O : T.Outputs J, Integrable T.plus.energy O.f.law ∧ Integrable T.minus.energy O.g.law ∧
      T.start + T.fresh ≤ O.left + O.right + (E/2 + c/8*L.cost - 3*Real.log 2/2) := by
  obtain ⟨rate,tail,nn,en,f,b⟩ := p
  obtain ⟨O,h,k,e⟩ := T.one J en
  exact ⟨O,h,k,by linarith only [b,e,mul_le_mul_of_nonneg_left J.bound nn,
    mul_le_mul_of_nonneg_right f L.cost_bound.1]⟩

/-- Data to be checked on the two strip coordinate systems at a fixed
level. The second disintegration may depend on the first output. -/
def Layer (L : Laws V M) (I : Laws W M) (zo zn ot : ℝ≥0∞) (Z c E : ℝ) :=
  ∃ (B : Reference I c Z) (S : Slice L) (T : Pass S),
    logZ zo ≤ T.start ∧ B.value ≤ T.fresh ∧
    ∀ J : Plan S, Price T J c E ∧
    ∀ O : T.Outputs J, Integrable T.plus.energy O.f.law → Integrable T.minus.energy O.g.law →
      Counts T.plus O.f zn ∧
      ∃ (S' : Slice L) (T' : Pass S'),
        O.right ≤ T'.start ∧ B.value ≤ T'.fresh ∧
        ∀ J' : Plan S', Price T' J' c E ∧
        ∀ O' : T'.Outputs J', Integrable T'.plus.energy O'.f.law →
          Integrable T'.minus.energy O'.g.law →
          Counts T'.plus O'.f ot ∧ ∃ Y : Complete B, O'.right ≤ Y.value

theorem two_passes (mt : MidpointTransport) (hc : 0 ≤ c)
    (fn : zn ≠ ⊤) (fo : ot ≠ ⊤) (data : Layer L I zo zn ot Z c E) :
    0 < ot ∧ Step (logZ zo) (logZ zn) (logZ ot) Z (E+c/4*L.cost) (c*I.cost) := by
  obtain ⟨B,S,T,src,y₁,first⟩ := data
  obtain ⟨J⟩ := couple mt S
  obtain ⟨p,next⟩ := first J
  obtain ⟨O,fi,gi,e₁⟩ := paid p
  obtain ⟨refill,S',T',same,y₂,second⟩ := next O fi gi
  obtain ⟨J'⟩ := couple mt S'
  obtain ⟨p',endpt⟩ := second J'
  obtain ⟨O',fi',gi',e₂⟩ := paid p'
  obtain ⟨periodic,Y,fin⟩ := endpt O' fi' gi'
  have b : O.left ≤ logZ zn := (counted_log J.hp O.ff fi refill fn).2
  obtain ⟨pos,u⟩ := counted_log J'.hp O'.ff fi' periodic fo
  let fee := E/2 + c/8*L.cost - 3*Real.log 2/2
  refine ⟨pos,T.start,B.value,O.left,O.right,O'.left,Y.value,Z-Y.value,fee,fee,
    src,B.half,?_,?_,b,u,by linarith,deficit mt hc Y,?_⟩
  · exact (add_le_add le_rfl y₁).trans e₁
  · exact (add_le_add same y₂).trans (e₂.trans (by gcongr))
  unfold fee
  exact le_of_eq (by ring)

def Data (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  ∃ (c : ℝ) (L : ∀ n, Laws (region (r.a.R j) n) (size r.a j)),
    c ∈ Ioc (0:ℝ) 1 ∧ ∀ n, n+2 ≤ last r.a j →
      Layer (L (n+2)) (L n) (r.Zo j p ν) (r.Zn j p ν) (r.Zot j p q ν)
        (logZ (r.ideal j)) c (expense r.a*((n:ℝ)+3)^7)

theorem steps {r : Run} {j : ℕ} {p q : Period} {ν : Channel}
    (mt : MidpointTransport) (num : Numeric r.a) (hb : 11616*r.a.C ≤ r.a.β)
    (fn : r.Zn j p ν ≠ ⊤) (fo : r.Zot j p q ν ≠ ⊤) (data : Data r j p q ν) :
    0 < r.Zot j p q ν ∧ ∃ (c : ℝ) (A : ℕ → ℝ), c ∈ Ioc (0:ℝ) 1 ∧
      (∀ n ≤ last r.a j, A n ∈ Icc 0 (r.a.C*r.a.β*(r.a.R j:ℝ)^3)) ∧
      ∀ n, n+2 ≤ last r.a j →
        Step (logZ (r.Zo j p ν)) (logZ (r.Zn j p ν)) (logZ (r.Zot j p q ν))
          (logZ (r.ideal j)) (expense r.a*((n:ℝ)+3)^7 + c/4*A (n+2)) (c*A n) := by
  obtain ⟨k,L,h,layer⟩ := data
  have pass (n) (hn : n+2 ≤ last r.a j) := two_passes mt h.1.le fn fo (layer n hn)
  exact ⟨(pass 0 (last_bound num j).1).1,k,fun n => (L n).cost,h,
    fun n _ => terminal num hb j n (L n),fun n hn => (pass n hn).2⟩

end Orient.Swap.Str
