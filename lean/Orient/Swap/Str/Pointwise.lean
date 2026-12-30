import Orient.Swap.Str.Ends

/-! Connect the physical estimates to the strip plans. All comparison
inequalities here are pointwise before taking an expectation. -/
noncomputable section
open Filter Set MeasureTheory Orient.Concrete Orient.Couple
namespace Orient.Swap.Str

variable {r : Run} {j n k : ℕ} {p q : Period} {ν : Channel} {both : Bool}
  {H K M c : ℝ}

abbrev FieldLaws (a : Params) (j n : ℕ) := Laws (region (a.R j) n) (size a j)

def Selected (r : Run) (j : ℕ) (p : Period) (ν : Channel) {n}
    (L : FieldLaws r.a j n) :=
  ∀ᵐ z ∂L.source, ∃ X, regularity r.a j X (motion (r.a.R j) (r.spacing j) p ν) ≠ 0 ∧
    z = cut (region (r.a.R j) n) (field r.a j (r.spacing j) p ν X)

structure Sample (F : Coordinates r.a j (k+1) both)
    (sub : strips (r.a.R j) (k+1) both ⊆ region (r.a.R j) n)
    (L : FieldLaws r.a j n) where
  H : ℝ
  K : ℝ
  src : HasEntropy (L.source.map F.white.project) H
  ideal : HasEntropy (L.ideal.map F.white.project) K
  avg : ∀ D ∈ F.blocks, (∫ z, ‖mean D z‖^2 ∂L.ideal) ≤ r.a.β*r.a.lam^2*(1+(↑(k+1:ℕ):ℝ))
  pass : Pass (F.slice sub L src ideal)

namespace Sample

variable {F : Coordinates r.a j (k+1) both}
  {sub : strips (r.a.R j) (k+1) both ⊆ region (r.a.R j) n}
  {L : FieldLaws r.a j n} (X : Sample (r := r) F sub L)

abbrev slice := F.slice sub L X.src X.ideal

def Local (p q : Period) (ν : Channel) (c : ℝ) (J : Plan X.slice) :=
  let R := r.a.R j
  let m := k+1
  let I := strips R m both
  let T := X.pass
  let log := r.logWeight j p q ν
  ∃ (G : Patch → ℝ) (A C D t u low : ℝ),
    SplitWith r j p q ν G ∧ 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ D ∧
    (C+D*A)*(width R m:ℝ)^2 ≤ c/6416*(r.a.Nstar:ℝ)^2*(1+(m:ℝ))^2 ∧
    t+u+4*r.a.margin j ≤ r.a.C/8*(1+(m:ℝ))^7 ∧
    ∀ᵐ z ∂(T.inputs J).law, ∃ (x y a b : Seam) (W : Lattice → ℝ),
      Crossed r j p ν m both x y a b ∧
      z.1 = (F.white.project x.field,F.white.project y.field) ∧
      low ≤ T.plus.energy (T.fstOut z) ∧ low ≤ T.minus.energy (T.sndOut z) ∧
      T.plus.energy (T.fstOut z) + T.minus.energy (T.sndOut z) -
        (T.old.energy (T.fstIn z) + T.ideal.energy (T.sndIn z)) =
          log x + log y - (log a + log b) ∧
      16*(∑ v ∈ I, W v^4) ≤ (mesh r.a R m:ℝ)^2*A^4 ∧
      change (G ∘ common R) x y a b ≤ C*mass₂ I (x.field-y.field) + t ∧
      change (barriers r j p ν) x y a b ≤
        D*(∑ v ∈ I, W v*chi (coord R m both v)*‖x.field v-y.field v‖^2)+u

theorem price {J : Plan X.slice} (v : r.a.Valid) (b : r.a.Cold)
    (al : Allowance r.a) (hk : k+1 ≤ last r.a j) (hc : c ∈ Ioc (0:ℝ) 1)
    (sel : Selected r j p ν L) (loc : X.Local p q ν c J)
    {E : ℝ} (he : expense r.a*(1+(↑(k+1:ℕ):ℝ))^7 ≤ E) : Price X.pass J c E := by
  obtain ⟨G,A,C,D,t,u,low,split,ha,hc',hd,cost,tail,data⟩ := loc
  have lam : 0 < r.a.lam := v.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine price_of_energy al F sub L X.src X.ideal b.1 lam hk sel X.avg X.pass J hc
    (add_nonneg hc' (mul_nonneg hd ha)) cost tail ⟨low,?_⟩ he
  filter_upwards [data] with z hz
  obtain ⟨x,y,a,b,W,swap,e,l,m,log,moment,smooth,walls⟩ := hz
  refine ⟨l,m,?_⟩
  have le := pair_cost F split swap W ha hc' hd moment smooth walls
  rw [sqCost,e,add_assoc (_ + _) ((C+D*A)*_),← sub_le_iff_le_add',log]
  exact le

end Sample

/-- Coordinates are supplied for the actual outer strip at n+2 and
both strips at n+1. No entropy inequality is required of the samples. -/
def Trials (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  let R := r.a.R j
  ∃ (c : ℝ) (L : ∀ n, FieldLaws r.a j n), c ∈ Ioc (0:ℝ) 1 ∧
    ∀ n, n+2 ≤ last r.a j →
    ∀ (F : Coordinates r.a j (n+2) false) (F' : Coordinates r.a j (n+1) true),
    Selected r j p ν (L (n+2)) ∧
    ∃ (B : Reference (L n) c (logZ (r.ideal j)))
      (X : Sample (r := r) F (strips_in false) (L (n+2))),
    logZ (r.Zo j p ν) ≤ X.pass.start ∧ B.value ≤ X.pass.fresh ∧
    ∀ J : Plan X.slice, X.Local p q ν c J ∧
    ∀ O : X.pass.Outputs J, Integrable X.pass.plus.energy O.f.law →
      Integrable X.pass.minus.energy O.g.law →
      Counts X.pass.plus O.f (r.Zn j p ν) ∧
      ∃ Y : Sample (r := r) F' ((strips_in true).trans (region_mono (R := R) (n+1).le_succ))
          (L (n+2)),
        O.right ≤ Y.pass.start ∧ B.value ≤ Y.pass.fresh ∧
        ∀ J' : Plan Y.slice, Y.Local p q ν c J' ∧
        ∀ O' : Y.pass.Outputs J', Integrable Y.pass.plus.energy O'.f.law →
          Integrable Y.pass.minus.energy O'.g.law →
          Counts Y.pass.plus O'.f (r.Zot j p q ν) ∧ ∃ Z : Complete B, O'.right ≤ Z.value

theorem data_of_trials (v : r.a.Valid) (b : r.a.Cold) (al : Allowance r.a) (rd : Ready r.a)
    (bud : Budget r.a) (t : Trials r j p q ν) : Data r j p q ν := by
  obtain ⟨c,L,hc,h⟩ := t
  refine ⟨c,L,hc,fun n hn => ?_⟩
  obtain ⟨F⟩ := rd j (n+1) hn false
  obtain ⟨F'⟩ := rd j n (by omega) true
  obtain ⟨sel,B,X,src,y,first⟩ := h n hn F F'
  refine ⟨B,X.slice,X.pass,src,y,fun J => ⟨X.price v b al hn hc sel (first J).1 ?_,?_⟩⟩
  · push_cast
    exact le_of_eq (by ring)
  intro O i k
  obtain ⟨refill,Y,mid,y',second⟩ := (first J).2 O i k
  refine ⟨refill,Y.slice,Y.pass,mid,y',fun J' =>
    ⟨Y.price v b al (by omega) hc sel (second J').1 ?_,(second J').2⟩⟩
  apply mul_le_mul_of_nonneg_left _ bud.1
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith

end Orient.Swap.Str
