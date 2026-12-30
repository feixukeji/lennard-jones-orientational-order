import Orient.Vib.Ideal

/-! Appendix C, the case with no free sites. First bound U in value on
the central representatives by telescoping the first insertion bound. -/
noncomputable section
open LJ LJ.Local LJ.Exp MeasureTheory Finset Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Vib

private lemma shift_unique (p : Period) {x y : Plane} (hx : x ∈ p.domain)
    (hy : y ∈ p.domain) {v : Lattice} (he : x = y+p.shift v) : y = x := by
  obtain ⟨s,hs,t,ht,rfl⟩ := hx
  obtain ⟨u,hu,w,hw,rfl⟩ := hy
  have e := congrArg (rotP p.angle).symm he
  simp only [Period.shift,map_add,map_smul,LinearIsometryEquiv.symm_apply_apply] at e
  have a := congrArg (fun z : Plane => z 0) e
  have b := congrArg (fun z : Plane => z 1) e
  simp [triPoint] at a b
  have j : t = w+(v.2:ℝ) := by
    apply mul_right_cancel₀ (show p.L*Real.sqrt 3 ≠ 0 by have := p.pos; positivity)
    linarith
  have i : s = u+(v.1:ℝ) := by
    apply mul_right_cancel₀ p.pos.ne'
    linarith [congrArg (· * p.L) j]
  have f {s u : ℝ} {k : ℤ} (hs : s ∈ Set.Ico (0:ℝ) 1) (hu : u ∈ Set.Ico (0:ℝ) 1)
      (a : s = u+k) : s = u := by
    have b : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [hs.1,hu.2])
    have c : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith [hs.2,hu.1])
    simpa [show k = 0 by omega] using a
  rw [f hs hu i,f ht hw j]

lemma wrap_self {p : Period} {x : Plane} (hx : x ∈ p.domain) : p.wrap x = x := by
  unfold Period.wrap
  split
  · rename_i h
    obtain ⟨hy,_,e⟩ := h.choose_spec
    exact shift_unique p hx hy e
  rfl

lemma value_bound {U : Correction} {η L b : ℝ} (h : small η L b U)
    {p : Period} (hp : L ≤ p.L) {X : Cloud} (dom : ∀ x ∈ X, x.1 ∈ p.domain)
    (sep : separated p η X) : U p X ≤ b*X.card := by
  induction X using Finset.induction_on with
  | empty => simp [h.1.1]
  | @insert a X ha ih =>
    have sub := subset_insert a X
    have w := ih (fun x hx => dom x (sub hx))
      (fun x hx y hy => sep x (sub hx) y (sub hy))
    let T := insert a X
    let e := T.equivFin.symm
    let f := fun i => (e i).val
    let i := e.symm ⟨a,mem_insert_self _ _⟩
    have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
    have u : univ.image f = T := by
      ext y
      rw [mem_image]
      exact ⟨fun ⟨j,_,hj⟩ => hj ▸ (e j).property,
        fun hy => ⟨e.symm ⟨y,hy⟩,mem_univ _,by simp [f]⟩⟩
    let x := fun j => (f j).1
    let σ := fun j => (f j).2
    let o : Fin 1 → Op T.card := fun _ => (i,none)
    have g : allowed η (some p) x o := by
      refine ⟨fun j k hj => sep _ (e j).property _ (e k).property (inj.ne hj),
        fun j k ne => (ne (Subsingleton.elim j k)).elim⟩
    have d := h.2.2 1 le_rfl (by decide) p hp _ x σ o g
    have r (A) : sector p U σ x A = U p (A.image f) := by
      unfold sector
      congr 1
      exact image_congr fun j _ => Prod.ext (wrap_self (dom _ (e j).property)) rfl
    have eq : (univ.erase i).image f = X := by
      rw [image_erase inj,u,show f i = a by simp [f,i]]
      exact erase_insert ha
    rw [tree_one,mul_one,List.ofFn_succ,List.ofFn_zero] at d
    simp only [o,mixed,r,u,eq] at d
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    unfold T at d
    linarith [(abs_le.mp d).2]

lemma entropy_empty {b : Record} (hb : b.free = 0) {Q : Measure b.Space}
    [IsProbabilityMeasure Q] {H : ℝ} (h : Entropy (b := b) Q H) : H = 0 := by
  have := Fin.isEmpty_iff.mpr hb
  obtain ⟨f,_,_,e,_,rfl⟩ := h
  have p := measure_univ (μ := Q)
  rw [e,Measure.volume_pi_eq_dirac 0,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,lintegral_dirac,ENNReal.ofReal_eq_one] at p
  have z (x : b.Space) : f x = 1 := by rw [Subsingleton.elim x 0,p]
  simp [z]

lemma logErr_nn {r : Run} (a : Numeric r.a) (c : r.a.Cold) (j : ℕ) : 0 ≤ r.a.logErr j := by
  have b := c.1
  have d := c.2.1
  have g := Real.log_nonneg (show 1 ≤ (r.a.M j:ℝ) by exact_mod_cast (size a j).2.2)
  unfold Params.logErr
  positivity

variable {r : Run} {B : Book} {j : ℕ}

lemma minL_le (av : Available r.a) (s : r.Spaced j) {p : Period} (hp : r.reference j p) :
    r.a.minL j ≤ p.L := by
  have v := av j _ (s.1 j le_rfl).1
  rw [Run.reference,Run.spacing] at hp
  rw [hp]
  cases j with
  | zero => exact v.1
  | succ j => exact v.2 j (Nat.lt_succ_self _)

def compared (r : Run) (B : Book) (j : ℕ) (p : Period) (b : Record)
    (Q : Measure b.Space) (H : ℝ) :=
  let y := ∫ x, x ∂Q
  let Y := b.placed p y
  let L := B.walls r j p b y
  let ℓ := r.spacing j
  let D := deviation p ℓ r.a.analytic Y
  let A := covered p ℓ r.a.analytic Y b.K
  ∀ skip : Finset (Fin L.length),
    let cost := ∫⁻ x, ∑ i ∈ skipᶜ, L.get i x ∂Q
    cost ≠ ⊤ →
    H + (∫ x, r.smooth j p (b.placed p x) ∂Q) - cost.toReal ≤
      -r.a.β*p.energy r.a.w.m r.a.w.n (points Y) + b.free*(r.F j ℓ - Real.log r.a.β) +
      ℓ * deriv (r.F j) ℓ / 2 * (A - b.free) +
      r.a.C * (D + b.depth p ℓ y + skip.card) + r.a.logErr j

lemma comparison_empty (ha : Numeric r.a) (v : r.a.Valid) (c : r.a.Cold)
    (av : Available r.a) (h : r.Input j) (s : r.Spaced j) (enc : Encoding r j B)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) {p : Period} {b : Record} (hb : b.free = 0)
    {Q : Measure b.Space} {H : ℝ} (e : b.lift ∈ B.piece r γ j p b)
    (onP : OnPiece B r γ j p b Q) (ent : Entropy (b := b) Q H) : compared r B j p b Q H := by
  obtain ⟨X,hX,eq⟩ := e
  change B.encode γ j p X = b at eq
  have g := (enc γ hγ hγ' p).2 X hX
  rw [eq] at g
  obtain ⟨_,_,_,K,dom,ncard,_,_,_,mean⟩ := g
  let y := ∫ x, x ∂Q
  let Y := b.placed p y
  have d : ∀ x ∈ Y, x.1 ∈ b.K ∧ x.1 ∈ p.domain := by
    intro x hx
    rw [K]
    have := Fin.isEmpty_iff.mpr hb
    simp only [Y,Record.placed,univ_eq_empty,image_empty,union_empty] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨mem_image_of_mem _ hi,by simpa [wrap_self (dom i)] using dom i⟩
  have area : covered p (r.spacing j) r.a.analytic Y b.K = 0 := by
    unfold covered
    dsimp only
    rw [sum_eq_zero (fun x hx => by simp [(d x hx).1]),zero_div]
  have w := value_bound (h.1 j le_rfl) (minL_le av s hX.1)
    (fun x hx => (d x hx).2) (mean Q onP).1
  have b₁ := (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).2.trans (ha.reserve.trans ha.big)
  have card : Y.card = b.fixed := (mean Q onP).2.1.trans (by
    simpa [hb] using ncard.symm)
  have u := w.trans (mul_le_mul_of_nonneg_right b₁ (Nat.cast_nonneg _))
  rw [card] at u
  have de : 0 ≤ deviation p (r.spacing j) r.a.analytic Y := by
    unfold deviation; apply sum_nonneg; intros; split <;> positivity
  have := Fin.isEmpty_iff.mpr hb
  have := onP.1
  have integ : (∫ x, r.smooth j p (b.placed p x) ∂Q) = r.smooth j p Y := by
    have a (x : b.Space) : b.placed p x = Y := congrArg _ (Subsingleton.elim x y)
    simp [a]
  have dep : b.depth p (r.spacing j) y = b.fixed := by simp [Record.depth]
  unfold compared
  dsimp only
  intro skip _cost
  rw [entropy_empty hb ent,integ,area,dep,show (b.free:ℝ) = 0 by exact_mod_cast hb]
  simp only [zero_mul,sub_zero,mul_zero,zero_add,add_zero,Run.smooth]
  have g₁ := mul_nonneg c.2.1.le de
  have g₂ := mul_nonneg c.2.1.le (Nat.cast_nonneg (α := ℝ) skip.card)
  exact le_trans (sub_le_self _ ENNReal.toReal_nonneg) (by linarith [logErr_nn ha c j])

end Orient.Vib
