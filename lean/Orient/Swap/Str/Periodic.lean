import Orient.Design.Timing
import Orient.Swap.Uniform

/-! Finiteness of the defective integral before applying the rarity
estimate. Only the first insertion bound is needed for the correction. -/
noncomputable section
open MeasureTheory LJ Set Filter Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.Str

variable {η L b : ℝ} {U : Correction} {q : Period} {X : Cloud}

lemma deletion (sm : small η L b U) (hl : L ≤ q.L)
    (hs : separated q η X) (dom : ∀ x ∈ X, x.1 ∈ q.domain)
    {x : Plane × Bits} (hx : x ∈ X) : |U q X-U q (X.erase x)| ≤ b := by
  let e := X.equivFin.symm
  let f := fun i => (e i).val
  let z := fun i => (f i).1
  let σ := fun i => (f i).2
  let i := e.symm ⟨x,hx⟩
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have eq : Finset.univ.image f = X := by
    ext w
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,h⟩ => h ▸ (e v).property,
      fun h => ⟨e.symm ⟨w,h⟩,Finset.mem_univ _,by simp [f]⟩⟩
  have eval (B) : sector q U σ z B = U q (B.image f) := by
    unfold sector
    congr 1
    exact Finset.image_congr fun k _ => Prod.ext (wrap_id (dom _ (e k).property)) rfl
  have h := sm.2.2 1 le_rfl (by decide) q hl _ z σ (fun _ => (i,none))
    ⟨fun j k n => hs _ (e j).property _ (e k).property (inj.ne n),
      fun j k n => (n (Subsingleton.elim _ _)).elim⟩
  have t : tree q z (fun _ : Fin 1 => (i,none)) = 1 := by simp [tree,Finset.filter_singleton]
  have hi : f i = x := by simp [f,i]
  simp only [t,mul_one,List.ofFn_succ,List.ofFn_zero,mixed,eval,Finset.image_erase inj,
    eq,hi] at h
  exact h

lemma correction_bound (sm : small η L b U) (hl : L ≤ q.L)
    (hs : separated q η X) (dom : ∀ x ∈ X, x.1 ∈ q.domain) :
    |U q X| ≤ X.card*|b| := by
  induction X using Finset.induction_on with
  | empty => simp [sm.1.1]
  | @insert u X hu ih =>
    have h := deletion sm hl hs dom (Finset.mem_insert_self u X)
    rw [Finset.erase_insert hu] at h
    have k := ih (fun x hx y hy => hs _ (Finset.mem_insert_of_mem hx)
      _ (Finset.mem_insert_of_mem hy)) (fun x hx => dom _ (Finset.mem_insert_of_mem hx))
    rw [Finset.card_insert_of_notMem hu,Nat.cast_succ,add_mul,one_mul]
    linarith [abs_sub_abs_le_abs_sub (U q (insert u X)) (U q X),le_abs_self b]

lemma row_bound (w : Window) (hη : 0 < η) (hr : η ≤ q.L)
    (hs : separated q η X) (x : X) : |row w q x.val.1 X| ≤ |pairTail w η η| := by
  let f := fun i : X × Lattice => Gen.V w.m w.n ‖imagePos q i-x.val.1‖
  have h := image_sum w hη le_rfl (imagePos q) (image_sep hs hr) x.val.1 f (by
    intro i hi
    have n : i ≠ (x,0) := by rintro rfl; simp [f,imagePos,shift_zero,V_zero] at hi
    exact ⟨by simpa [imagePos,shift_zero] using image_sep hs hr i (x,0) n,rfl⟩)
  have e : (∑' i, f i) = row w q x.val.1 X := (row_tsum w hη hs hr x).2
  rw [← e]
  exact h.2.trans (le_abs_self _)

lemma energy_bound (w : Window) (hη : 0 < η) (hr : η ≤ q.L)
    (hs : separated q η X) (dom : ∀ x ∈ X, x.1 ∈ q.domain) :
    |q.energy w.m w.n (points X)| ≤ X.card*|pairTail w η η| := by
  rw [period_energy w hη hs hr dom,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul X _ _ fun x hx => row_bound w hη hr hs ⟨x,hx⟩

variable {a : Params} {j : ℕ}

lemma domain_measurable (q : Period) : MeasurableSet q.domain := by
  let I := {t : ℚ // (t:ℝ) < 1}
  let f := fun u : ℝ × ℝ => u.1 • q.shift (1,0) + u.2 • q.shift (0,1)
  have e : q.domain = ⋃ t : I, f '' (Icc (0:ℝ) t.val ×ˢ Icc (0:ℝ) t.val) := by
    ext y
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨t,l,r⟩ := exists_rat_btwn (max_lt hu.2 hv.2)
      exact mem_iUnion.mpr ⟨⟨t,r⟩,(u,v),⟨⟨hu.1,(le_max_left _ _).trans l.le⟩,
        hv.1,(le_max_right _ _).trans l.le⟩,rfl⟩
    intro hy
    obtain ⟨t,⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := mem_iUnion.mp hy
    exact ⟨u,⟨hu.1,hu.2.trans_lt t.property⟩,v,⟨hv.1,hv.2.trans_lt t.property⟩,rfl⟩
  rw [e]
  exact MeasurableSet.iUnion fun t => ((isCompact_Icc.prod isCompact_Icc).image
    (show Continuous f by unfold f; fun_prop)).measurableSet

set_option maxHeartbeats 600000 in
theorem bad_finite (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j)
    (hL : a.minL j ≤ q.L) (hq : a.η ≤ q.L) : (run a U).Zbad j q ≠ ⊤ := by
  let r := run a U
  have hη := v.2.2.1
  have hb := cold.1
  have hκ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨N,count⟩ := count_domain hη q
  let B := Real.exp (|a.β*a.μ| * N + (a.β*(N*|pairTail a.w a.η a.η|) + N*|a.budget j|))
  have h (X : Cloud) (dom : ∀ x ∈ X, x.1 ∈ q.domain) : r.W j q X ≤ B := by
    by_cases hs : separated q a.η X
    · have card := count X hs dom
      have e := energy_bound a.w hη hq hs dom
      have c := correction_bound (hi.1 j le_rfl) hL hs dom
      have d : r.smooth j q X ≤ a.β*(N*|pairTail a.w a.η a.η|) + N*|a.budget j| := by
        rw [Run.smooth,neg_mul,← mul_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (e.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (abs_nonneg _)))) hb.le)
          ((le_abs_self _).trans (c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
            (abs_nonneg _))))
      rw [Run.W,mul_assoc]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (mul_range (hard_range ..) (bits_range (a := a) (U := U) j q X X)).2).trans
        (Real.exp_le_exp.mpr (add_le_add (chem_bound hb hκ card) d))
    simp only [Run.W,show r.a = a from rfl,hard_zero hη hs,mul_zero,zero_mul]
    exact (Real.exp_pos _).le
  have hv : volume q.domain ≠ ⊤ :=
    ((measure_mono (domain_ball q)).trans_lt measure_closedBall_lt_top).ne
  let F (X : Cloud) := if r.bad j q X then ENNReal.ofReal (r.W j q X) else 0
  let G (X : Cloud) := if ∀ x ∈ X, x.1 ∈ q.domain then F X else 0
  have same : integrate (a.topBit j+1) q.domain F = integrate (a.topBit j+1) q.domain G := by
    refine tsum_congr fun n => congrArg (_ * ·) (lintegral_congr_ae ?_)
    have hd := domain_measurable q
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => hd)] with x hx
    refine Finset.sum_congr rfl fun σ _ => (ite_eq_left ?_).symm
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hx i (mem_univ i)
  change integrate (a.topBit j+1) q.domain F ≠ ⊤
  rw [same]
  refine mass_bounded (c := B) hv fun Y _ => ?_
  unfold G F
  split_ifs <;> first | exact bot_le | exact ENNReal.ofReal_le_ofReal (h _ (by assumption))

end Orient.Swap.Str
