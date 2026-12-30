import Orient.Vib.Gra.Prepare
import Orient.Vib.Gra.ChartShell

/-! Physical correction on one fixed family of lattice lists throughout
an encoded fibre. The reference and physical lists have the same radius. -/
noncomputable section
open LJ hiding phi
open LJ.Exp Finset Orient.Concrete MeasureTheory
open scoped Classical
namespace Orient.Vib

variable {b : Record} {p : Period} {r : Run} {B : Book} {j : ℕ}
  {γ : ℝ} {Q : Measure b.Space} {y : b.Space}

def depthScale (r : Run) (j : ℕ) := 10*listRadius r.a*r.spacing j

lemma list_scale (h : r.a.Valid) (s : r.Spaced j) :
    5 ≤ listRadius r.a ∧ 5 ≤ listRadius r.a*r.spacing j := by
  let m := r.a.w.m
  let n := r.a.w.n
  have hn : 2 < n := by unfold n; linarith [r.a.w.hn]
  have a := (s.1 j le_rfl).1
  have p : 0 < r.tRef j := zero_lt_one.trans (h.2.2.2.1.trans_le a.1)
  have l := ell_pos hn r.a.w.hm (p.trans_le a.2)
  have le : ell m n r.a.thi ≤ r.spacing j :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p a.2
      (neg_nonpos.mpr (div_nonneg zero_le_one (by linarith)))) (Gen.spacing_pos hn r.a.w.hm).le
  have u : 5 ≤ listRadius r.a := by
    have w := div_nonneg (by norm_num : (0:ℝ) ≤ 10) l.le
    unfold listRadius
    linarith
  refine ⟨u,le_trans ?_ (mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ listRadius r.a))⟩
  unfold listRadius m n
  rw [add_mul,div_mul_cancel₀ _ l.ne']
  linarith

def ListCharts (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :=
  ∀ k : ℕ, ∀ i : Fin b.free, i ∉ shallow p b y (depthScale r j*2^k) →
    DiscChart (p.lift (points (b.placed p y))) (y i) (r.spacing j)
      (Root.chartSize (listRadius r.a) k)

def correctionList (c : ListCharts r j p b y) (A : Frames b) (x : b.Space)
    (k : ℕ) (i : Fin b.free) :=
  if h : i ∉ shallow p b y (depthScale r j*2^k) then
    phi (r.U j) (offsets (listRadius r.a*2^k)) k
      ((c k i h).patch (Root.displace p b y x) (A i))
  else 0

lemma choose_charts (atlas : Atlas b p y (r.spacing j)) (hc : 5 ≤ listRadius r.a) :
    Nonempty (ListCharts r j p b y) :=
  ⟨fun k i h => Classical.choice (Root.deep_chart (k := k) (i := i) atlas hc h)⟩

lemma correctionList_sum {v : Root.Labels b → Root.Labels b → Lattice} {t : ℝ}
    (hv : Root.LiftChoice p b y v t) (hr : 8*t ≤ p.L) (input : r.Input j)
    (val : r.a.Valid) (s : r.Spaced j) (m : Margin r.a (r.spacing j))
    (card : (b.placed p y).card = b.fixed+b.free)
    (c : ListCharts r j p b y) (A : Frames b) (k : ℕ) (le : 2^k ≤ t)
    (x : b.Space) (rel : b.rel p r.a.pairTol y x)
    (sep : separated p r.a.η (b.placed p x)) (cx : (b.placed p x).card = b.fixed+b.free) :
    ∑ i, correctionList c A x k i =
      Root.deepShell p (r.U j) b x y v (depthScale r j) k := by
  obtain ⟨hc,hC⟩ := list_scale val s
  unfold Root.deepShell
  rw [← sum_filter_of_ne (s := univ) (p := fun i => i ∉ shallow p b y (depthScale r j*2^k))
    (by intro i _ z; by_contra h; simp [correctionList,h] at z)]
  have eq : univ.filter (fun i => i ∉ shallow p b y (depthScale r j*2^k)) =
      (shallow p b y (depthScale r j*2^k))ᶜ := by ext; simp
  rw [eq]
  refine sum_congr rfl fun i hi => ?_
  have d := mem_compl.mp hi
  rw [correctionList,dite_eq_left d]
  exact (Root.contribution_eq hv hr (input.1 _ le_rfl).1 m.eta.le card rel
    (by linarith [m.small]) sep cx k le (by linarith [m.gap,m.eta]) hc hC i (c k i d) (A i)).symm

theorem Prepared.physical_lists
    {f : Fans b p (∫ x, x ∂Q) (r.spacing j)}
    (h : Prepared r B j γ p b Q f) (val : r.a.Valid) (input : r.Input j) (s : r.Spaced j)
    (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (k : ℕ) {D : ℝ} (hr : 8*2^k ≤ p.L) (span : p.L ≤ D*2^k) :
    let y := ∫ x, x ∂Q
    let C := (8*D/r.a.η+5)^2
    Nonempty (ListCharts r j p b y) ∧
    ∀ (c : ListCharts r j p b y) (A : Frames b) (x : b.Space),
      x = y ∨ x ∈ B.piece r γ j p b →
      |r.U j p (b.placed p x) - ∑ m ∈ range (k+1), ∑ i, correctionList c A x m i| ≤
        r.a.budget j*C*(64*C+1)/((2:ℝ)^k)^2 +
        Root.rootCharge b r.a.η (depthScale r j) (r.a.budget j)*(4/3) := by
  intro y C
  obtain ⟨hc,hC⟩ := list_scale val s
  have pos : 0 < depthScale r j := by unfold depthScale; linarith
  obtain ⟨v,z,near,e⟩ := h.deep k D _ pos hr span
  obtain ⟨X,hX,eq⟩ := piece
  change B.encode γ j p X = b at eq
  have g := (enc γ hγ hγ' p).2 X hX
  rw [eq] at g
  obtain ⟨_,_,_,_,_,card,_,_,_,mean⟩ := g
  have cy := (mean Q onP).2.1.trans card.symm
  refine ⟨choose_charts h.atlas hc,fun c A x hx => ?_⟩
  have info : b.rel p r.a.pairTol y x ∧ separated p r.a.η (b.placed p x) ∧
      (b.placed p x).card = b.fixed+b.free := by
    rcases hx with rfl|hx
    · refine ⟨fun i j w => ?_,(mean Q onP).1,cy⟩
      simp only [y,sub_self,norm_zero]
      exact mul_nonneg h.margin.tol.le (norm_nonneg _)
    have q := mean (Measure.dirac x) (Root.on_dirac hx)
    simp only [integral_dirac] at q
    exact ⟨h.relative _ hx,q.1,q.2.1.trans card.symm⟩
  have hv : Root.LiftChoice p b y v (2^k) := ⟨z,near⟩
  rw [sum_congr rfl (fun m hm => correctionList_sum hv hr input val s h.margin cy c A m
    (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hm)))
    x info.1 info.2.1 info.2.2)]
  exact e x hx

end Orient.Vib
