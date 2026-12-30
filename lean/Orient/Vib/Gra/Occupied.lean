import Orient.Vib.Gra.Share
import Orient.Vib.Gra.Lift
import Orient.Vib.Whiten

/-! The area formula with the multiplicity and the fixed set of a record. -/
noncomputable section
open LJ LJ.Local Finset MeasureTheory Orient.Rigid
open scoped Classical
namespace Orient.Vib
def stress (x A N : ℝ) (f : ℝ → ℝ) := x*deriv f x/2*(A-N)

variable {p : Period} {b : Record} {y : b.Space} {l q : ℝ}

def vertex (b : Record) (p : Period) (y : b.Space) (i : Fin b.fixed ⊕ Fin b.free) :
    Plane × Bits := (p.wrap (b.pos y i),∅)

lemma vertices_eq (b : Record) (p : Period) (y : b.Space) :
    b.placed p y = univ.image (vertex b p y) := by
  ext z
  simp only [Record.placed,mem_union,mem_image,mem_univ,true_and,Sum.exists]
  rfl

lemma labels_injective (card : (b.placed p y).card = b.fixed+b.free) :
    Function.Injective (vertex b p y) := by
  rw [vertices_eq] at card
  apply Set.injOn_univ.mp
  rw [← coe_univ]
  apply card_image_iff.mp
  simpa using card

lemma placed_sum (card : (b.placed p y).card = b.fixed+b.free)
    (g : Plane × Bits → ℝ) :
    ∑ z ∈ b.placed p y, g z =
      (∑ i, g (p.wrap (b.pin i),∅)) + ∑ i, g (p.wrap (y i),∅) := by
  rw [vertices_eq,sum_image (labels_injective card).injOn,Fintype.sum_sum_type]
  rfl

abbrev lifted (b : Record) (p : Period) (y : b.Space) := (p.lift (points (b.placed p y))).val

lemma free_covered (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (l q : ℝ) :
    covered p l q (b.placed p y) b.K =
      ∑ i, share l q (lifted b p y) (p.wrap (y i)) := by
  have k (i) : p.wrap (b.pin i) ∈ b.K := fixed.symm ▸ mem_image_of_mem _ (mem_univ i)
  have f (i) : p.wrap (y i) ∉ b.K := by
    rw [fixed]
    intro hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    have e : (Sum.inl j : Fin b.fixed ⊕ Fin b.free) = .inr i :=
      labels_injective card (Prod.ext hj rfl)
    contradiction
  rw [covered_eq,placed_sum card]
  simp only [k,f,not_true_eq_false,not_false_eq_true,ite_false,ite_true,sum_const_zero,zero_add]

abbrev Fans (b : Record) (p : Period) (y : b.Space) (l : ℝ) :=
  (i : Fin b.free) → Fan l (lifted b p y) (p.wrap (y i))

def radialTotal (f : Fans b p y l) (a : Fin b.free → ℝ) :=
  ∑ i, (f i).radialSum (a i)

def spokeError (f : Fans b p y l) (a : Fin b.free → ℝ) :=
  ∑ i, (f i).frameError (a i)

structure Occupied (b : Record) (p : Period) (y : b.Space) (l q : ℝ)
    (f : Fans b p y l) : Prop where
  star : ∀ i, (f i).tolerance = starError l (lifted b p y) (p.wrap (y i))
  cost : ∑ i, (f i).tolerance^2 ≤ deviation p l q (b.placed p y)
  area : ∀ a, |radialTotal f a - 3*(covered p l q (b.placed p y) b.K-b.free)| ≤ spokeError f a
  fit : ∃ a, spokeError f a ≤ 294*deviation p l q (b.placed p y)

lemma occupied (hl : 0 < l) (hq : q ≤ 1/100) {R : ℝ} (hr : 13/10*l ≤ R)
    (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i)))
    (buffer : ∀ i, ∀ z ∈ b.placed p y, sepDist p z.1 (y i) ≤ R →
      Good l q (lifted b p y) z.1) :
    ∃ f, Occupied b p y l q f := by
  have good := free_buffer hl hr buffer
  choose f opt small using fun i => Fan.optimal (good i).1
  have tol (i) := (small i).trans hq
  have cost : ∑ i, (f i).tolerance^2 ≤ deviation p l q (b.placed p y) := by
    unfold deviation
    rw [placed_sum card]
    apply le_add_of_nonneg_of_le
    · apply sum_nonneg; intros; split <;> positivity
    apply sum_le_sum
    intro i _
    rw [opt i,ite_eq_left (good i).1]
    exact le_rfl
  refine ⟨f,opt,cost,?_,?_⟩
  · intro a
    have e (i) := (f i).share_error hl (tol i) (good i).1
      (fun k => (good i).2 _ ((f i).mem k) ((f i).spoke k)) (a i)
    have w := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => e i))
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at w
    rw [free_covered card fixed]
    exact w
  choose a fit using fun i => (f i).fit hl (by linarith [tol i])
  refine ⟨a,le_trans ?_ (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 294))⟩
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have e := sum_le_sum (s := univ) fun k _ => pow_le_pow_left₀ dist_nonneg (fit i k) 2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  simp only [dist_eq_norm] at e
  exact e.trans_eq (by ring)

theorem occupied_of_encoding {r : Run} {B : Book} {j : ℕ} {γ : ℝ} {Q : Measure b.Space}
    (hl : 0 < r.spacing j) (hq : r.a.analytic ≤ 1/100) (hr : 2 ≤ r.a.buffer)
    (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q) :
    ∃ f, Occupied b p (∫ x, x ∂Q) (r.spacing j) r.a.analytic f := by
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have w := (enc γ hγ hγ' p).2 X hX
  rw [e] at w
  obtain ⟨_,_,_,fixed,_,card,_,_,_,mean⟩ := w
  obtain ⟨_,n,_,g,_⟩ := mean Q onP
  have bound : (2:ℝ) ≤ r.a.buffer := by exact_mod_cast hr
  exact occupied hl hq (mul_le_mul_of_nonneg_right (by linarith : (13:ℝ)/10 ≤ r.a.buffer)
    hl.le) (n.trans card.symm) fixed g

lemma Occupied.stress {f : Fans b p y l} (h : Occupied b p y l q f)
    (a : Fin b.free → ℝ) (F : ℝ → ℝ) :
    |l*deriv F l/6 * radialTotal f a - stress l (covered p l q (b.placed p y) b.K)
      b.free F| ≤ |l*deriv F l/6| * spokeError f a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.area a) (abs_nonneg _))
  rw [← abs_mul,Vib.stress]
  exact le_of_eq (congrArg abs (by ring))

end Orient.Vib
