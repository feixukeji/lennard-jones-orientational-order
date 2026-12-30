import Orient.Vib.Gra.Shallow
import Orient.Vib.Gra.Shell
import Orient.Vib.Gra.RecordRank

/-! Delete fixed roots and shallow shells from the actual rank expansion. -/
noncomputable section
open LJ Finset Orient.Concrete
open scoped Classical
namespace Orient.Vib.Root
variable {η δ L R : ℝ} {U : Correction} {b : Record} {p : Period}
  {x y : b.Space}

def shellCharge (η δ : ℝ) := (1+(4/η+5)^2*4^6)*δ

lemma plane_norm (h : small η L δ U) : PlaneNorm η U δ := by
  intro n a c
  exact h.2.2 n a (by omega) none (by simp [c])

def contribution (p : Period) (U : Correction) (b : Record) (x : b.Space)
    (v : Labels b → Labels b → Lattice) (k : ℕ) (i : Labels b) :=
  shellValue U (copyAt b p x v i) univ i k

lemma contribution_bound (h : small η L δ U) (he : 0 < η) (hd : 0 ≤ δ)
    (sep : separated p η (b.placed p x)) (card : (b.placed p x).card = b.fixed+b.free)
    (v : Labels b → Labels b → Lattice) (k : ℕ) (i : Labels b) :
    |contribution p U b x v k i| ≤ shellCharge η δ*(1/16:ℝ)^k := by
  have m (i) : vertex b p x i ∈ b.placed p x := by
    rw [vertices_eq]; exact mem_image_of_mem _ (mem_univ _)
  apply shell_bound h.1 (plane_norm h) hd he (mem_univ i)
  intro j _ a _ ne
  have u := sep _ (m j) _ (m a) ((labels_injective card).ne ne)
  have z := sep_le_wrap p (copyAt b p x v i j) (copyAt b p x v i a)
  simp only [copyAt,wrap_add] at z
  exact u.trans_le z

def deepShell (p : Period) (U : Correction) (b : Record) (x y : b.Space)
    (v : Labels b → Labels b → Lattice) (R : ℝ) (k : ℕ) :=
  ∑ i ∈ (shallow p b y (R*2^k))ᶜ, contribution p U b x v k (.inr i)

def rootCharge (b : Record) (η R δ : ℝ) :=
  ((b.fixed:ℝ)+b.K.card*(4*R/η+5)^2)*shellCharge η δ

lemma delete_bound (h : small η L δ U) (he : 0 < η) (hd : 0 ≤ δ)
    (sep : separated p η (b.placed p x)) (card : (b.placed p x).card = b.fixed+b.free)
    (sy : separated p η (b.placed p y)) (cy : (b.placed p y).card = b.fixed+b.free)
    (v : Labels b → Labels b → Lattice) (hr : 0 < R) (k : ℕ) :
    |(∑ i, contribution p U b x v k i)-deepShell p U b x y v R k| ≤
      rootCharge b η R δ * (1/4:ℝ)^k := by
  let T := (2:ℝ)^k
  have t1 : 1 ≤ T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  let s := shallow p b y (R*T)
  let f := contribution p U b x v k
  have le := contribution_bound h he hd sep card v k
  have c : (s.card:ℝ) ≤ b.K.card*(4*R/η+5)^2*T^2 := by
    have tp : 0 < T := by linarith
    apply (shallow_count he (mul_pos hr tp) sy cy).trans
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    simp only [div_eq_mul_inv]
    linarith
  have d : (b.fixed:ℝ)+s.card ≤ (b.fixed+b.K.card*(4*R/η+5)^2)*T^2 := by
    linarith only [c,mul_le_mul_of_nonneg_left (one_le_pow₀ t1 (n := 2)) (Nat.cast_nonneg b.fixed)]
  rw [Fintype.sum_sum_type]
  change |(∑ i, f (.inl i)) + (∑ i, f (.inr i)) - (∑ i ∈ sᶜ, f (.inr i))| ≤ _
  rw [← sum_add_sum_compl s (fun i => f (.inr i)),← add_assoc,add_sub_cancel_right]
  have u := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
    fun i _ => le (Sum.inl i))
  have w := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := s)
    fun i _ => le (Sum.inr i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  rw [sum_const,nsmul_eq_mul] at w
  refine (abs_add_le _ _).trans ((add_le_add u w).trans ?_)
  rw [← add_mul]
  have q : 0 ≤ shellCharge η δ*(1/16:ℝ)^k := by unfold shellCharge; positivity
  refine (mul_le_mul_of_nonneg_right d q).trans_eq ?_
  have eq : T^2*(1/16:ℝ)^k = (1/4:ℝ)^k := by
    unfold T
    rw [pow_right_comm,← mul_pow]; norm_num
  unfold rootCharge
  rw [← eq]; ring

theorem deep_sum (h : small η L δ U) (he : 0 < η) (hd : 0 ≤ δ)
    (sep : separated p η (b.placed p x)) (card : (b.placed p x).card = b.fixed+b.free)
    (sy : separated p η (b.placed p y)) (cy : (b.placed p y).card = b.fixed+b.free)
    (v : Labels b → Labels b → Lattice) (hr : 0 < R) (k : ℕ) :
    |planeSum p U b x v (2^k) - ∑ j ∈ range (k+1), deepShell p U b x y v R j| ≤
      rootCharge b η R δ * (4/3) := by
  have h0 : 0 ≤ rootCharge b η R δ := by unfold rootCharge shellCharge; positivity
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have w := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := range (k+1)) fun j _ =>
    delete_bound h he hd sep card sy cy v hr j)
  rw [sum_sub_distrib,sum_comm,← mul_sum] at w
  simp only [contribution,shell_sum] at w
  refine w.trans (mul_le_mul_of_nonneg_left ?_ h0)
  refine (g.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def DeepApproximation (r : Run) (B : Book) (γ : ℝ) (j : ℕ) (p : Period)
    (b : Record) (y : b.Space) :=
  ∀ k : ℕ, ∀ A R : ℝ, 0 < R → 8*2^k ≤ p.L → p.L ≤ A*2^k →
    let C := (8*A/r.a.η+5)^2
    ∃ v : Labels b → Labels b → Lattice, (∀ i, v i i = 0) ∧
      (∀ i j, sepDist p (b.pos y j) (b.pos y i) < 2*2^k →
        ‖copyAt b p y v i j-b.pos y i‖ < 2*2^k) ∧
      ∀ x : b.Space, x = y ∨ x ∈ B.piece r γ j p b →
        |r.U j p (b.placed p x) -
          ∑ m ∈ range (k+1), deepShell p (r.U j) b x y v R m| ≤
          r.a.budget j*C*(64*C+1)/((2:ℝ)^k)^2 + rootCharge b r.a.η R (r.a.budget j)*(4/3)

theorem deep_approximation {r : Run} {B : Book} {γ : ℝ} {j : ℕ} {Q : MeasureTheory.Measure b.Space}
    (v : r.a.Valid) (input : r.Input j) (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (h : Approximation r B γ j p b (∫ z, z ∂Q)) :
    DeepApproximation r B γ j p b (∫ z, z ∂Q) := by
  obtain ⟨X,hX,eq⟩ := piece
  change B.encode γ j p X = b at eq
  have e := (enc γ hγ hγ' p).2 X hX
  rw [eq] at e
  obtain ⟨_,_,_,_,_,card,_,_,_,mean⟩ := e
  have sy := (mean Q onP).1
  have cy := (mean Q onP).2.1.trans card.symm
  have hd := (budget_le v.2.2.2.2.2.2.2.2.2.2.1 j).1
  intro k A R hr ha ht _
  obtain ⟨w,h0,hc,hw⟩ := h (2^k) A (one_le_pow₀ (by norm_num)) ha ht
  refine ⟨w,h0,hc,fun x hx => ?_⟩
  have info : separated p r.a.η (b.placed p x) ∧ (b.placed p x).card = b.fixed+b.free := by
    rcases hx with rfl|hx
    · exact ⟨sy,cy⟩
    have q := mean (MeasureTheory.Measure.dirac x) (on_dirac hx)
    simp only [MeasureTheory.integral_dirac] at q
    exact ⟨q.1,q.2.1.trans card.symm⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (hw x hx)
    (deep_sum (input.1 j le_rfl) v.2.2.1 hd info.1 info.2 sy cy w hr k))

end Orient.Vib.Root
