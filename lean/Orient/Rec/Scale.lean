import Orient.Rec.Cells

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Concrete.Code

lemma nearest (p : Period) (x z : Plane) (k : Lattice) :
    gauge p (liftAt p z x-z) ≤ gauge p (x+p.shift k-z) := by
  have near (t : ℝ) (m : ℤ) : |t-⌊t/p.L+1/2⌋*p.L| ≤ |t+m*p.L| := by
    let n := ⌊t/p.L+1/2⌋
    have a : (n:ℝ) ≤ t/p.L+1/2 := Int.floor_le _
    have b : t/p.L+1/2 < n+1 := Int.lt_floor_add_one _
    have e := (le_div_iff₀ p.pos).mp (show (n:ℝ)-1/2 ≤ t/p.L by linarith)
    have f := (div_lt_iff₀ p.pos).mp (show t/p.L < n+1/2 by linarith)
    change |t-n*p.L| ≤ _
    rcases lt_trichotomy (n+m) 0 with h|h|h
    · have u := mul_le_mul_of_nonneg_right
        (show (n:ℝ)+m ≤ -1 by exact_mod_cast (by omega : n+m ≤ -1)) p.pos.le
      rw [abs_le]
      constructor <;> linarith [neg_le_abs (t+m*p.L),p.pos]
    · have u : (n:ℝ)+m = 0 := by exact_mod_cast h
      rw [show (m:ℝ) = -n by linarith,neg_mul,← sub_eq_add_neg]
    have u := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ n+m by exact_mod_cast (by omega : 1 ≤ n+m)) p.pos.le
    rw [abs_le]
    constructor <;> linarith [le_abs_self (t+m*p.L),p.pos]
  let i : Lattice := (⌊p.u (x-z)/p.L+1/2⌋,⌊p.v (x-z)/p.L+1/2⌋)
  change gauge p (x-p.shift i-z) ≤ _
  rw [show x-p.shift i-z = (x-z)+p.shift (-i) by rw [p.shift_neg]; abel,
    show x+p.shift k-z = (x-z)+p.shift k by abel]
  change max |p.u _| |p.v _| ≤ max |p.u _| |p.v _|
  rw [(p.uv_shift _ _).1,(p.uv_shift _ _).2,(p.uv_shift _ _).1,(p.uv_shift _ _).2]
  simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_mul,← sub_eq_add_neg]
  exact max_le_max (near _ _) (near _ _)

lemma gauge_smul (p : Period) {s : ℝ} (hs : 0 ≤ s) (x : Plane) :
    gauge p (s • x) = s * gauge p x := by
  simp only [gauge,map_smul,PiLp.smul_apply,smul_eq_mul]
  rw [mul_div_assoc,show 2*(s*((rotP p.angle).symm x) 1) =
    s*(2*((rotP p.angle).symm x) 1) by ring,← mul_sub,mul_div_assoc,
    abs_mul,abs_mul,abs_of_nonneg hs,mul_max_of_nonneg _ _ hs]

lemma rescale_near {x y : Plane} {ℓ : ℝ} (h : 0 < ℓ) :
    near 1 (ℓ⁻¹ • x) (ℓ⁻¹ • y) ↔ near ℓ x y := by
  simp only [near,ne_eq,smul_right_inj (inv_ne_zero h.ne'),← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one,mul_comm ℓ]

lemma rescale_cross {u v : Plane} {ℓ : ℝ} (h : 0 < ℓ) (e : 0 < Local.cross u v) :
    0 < Local.cross (ℓ⁻¹ • u) (ℓ⁻¹ • v) := by
  have he : Local.cross (ℓ⁻¹ • u) (ℓ⁻¹ • v) = (ℓ⁻¹)^2 * Local.cross u v := by
    simp only [Local.cross,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [he]
  positivity

lemma rescale_good {x : Plane} {S : Set Plane} {ℓ q : ℝ} (h : 0 < ℓ) (g : Good ℓ q S x) :
    Good 1 q ((ℓ⁻¹ • ·) '' S) (ℓ⁻¹ • x) := by
  obtain ⟨hx,v,hi,hm,ha,ht⟩ := g
  refine ⟨mem_image_of_mem _ hx,fun i => ℓ⁻¹ • v i,
    fun i j e => hi ((smul_right_inj (inv_ne_zero h.ne')).mp e),fun i =>
      ⟨mem_image_of_mem _ (hm i).1,(rescale_near h).mpr (hm i).2⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ he
    obtain ⟨i,rfl⟩ := ha z hz ((rescale_near h).mp he)
    exact ⟨i,rfl⟩
  intro i
  have e (v : Plane) : err 1 (ℓ⁻¹ • v) = err ℓ v := by
    simp [err,norm_smul,div_eq_inv_mul,abs_of_pos h,mul_pow]
  simp only [← smul_sub,e]
  exact ⟨(ht i).1,(ht i).2.1,rescale_cross h (ht i).2.2⟩

def rescale (S : Config) {ℓ : ℝ} (h : 0 < ℓ) : Config := by
  refine ⟨(ℓ⁻¹ • ·) '' S.val,fun t => ((S.2 (ℓ*t)).image (fun x => ℓ⁻¹ • x)).subset ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,he⟩
  refine ⟨x,⟨hx,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    inv_mul_le_iff₀ h] at he
  exact he

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

lemma support_wrap {y : Plane} (h : y ∈ support p X) :
    ∃ a ∈ X, a.1 = p.wrap y := by
  obtain ⟨x,⟨⟨a,ha,he⟩,hd⟩,v,hv⟩ := mem_iUnion₂.mp h
  dsimp only at hv
  rw [← hv,add_comm,p.wrap_shift hd]
  exact ⟨a,ha,he⟩

lemma unwrapped_good {y : Plane} {ℓ q : ℝ} (hy : y ∈ support p X)
    (hg : Good ℓ q (support p X) (p.wrap y)) : Good ℓ q (support p X) y := by
  obtain ⟨v,hv⟩ := (p.wrap_spec y).2
  have shift (x : Plane) (h : x ∈ support p X) (k : Lattice) : x+p.shift k ∈ support p X := by
    obtain ⟨z,hz,w,rfl⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨z,hz,w+k,by dsimp only; rw [p.shift_add]; abel⟩
  obtain ⟨_,g,hi,hm,ha,ht⟩ := hg
  refine ⟨hy,fun i => g i + p.shift v,fun _ _ e => hi (add_right_cancel e),?_,?_,?_⟩
  · intro i
    refine ⟨shift _ (hm i).1 _,?_⟩
    have h := (hm i).2
    conv => arg 2; rw [hv]
    simpa only [near,ne_eq,add_left_inj,add_sub_add_right_eq_sub] using h
  · intro z hz hn
    have hz' := shift z hz (-v)
    rw [p.shift_neg,← sub_eq_add_neg] at hz'
    have e : near ℓ (p.wrap y) (z-p.shift v) := by
      refine ⟨fun e => hn.1 ((sub_eq_iff_eq_add.mp e).trans hv.symm),?_⟩
      have e : z-p.shift v-p.wrap y = z-y := by
        conv_rhs => rw [hv]
        abel
      rw [e]
      exact hn.2
    obtain ⟨i,hi⟩ := ha _ hz' e
    exact ⟨i,by simp only [hi,sub_add_cancel]⟩
  intro i
  have e (x : Plane) : x+p.shift v-y = x-p.wrap y := by
    conv_lhs => rhs; rw [hv]
    abel
  simpa only [e,add_sub_add_right_eq_sub] using ht i

lemma regular_good (hx : r.admissible j p X)
    (st : ∀ x ∈ fixed r j p X, 32*p.L/2^Q.1 < gauge p (liftAt p (ctr p Q) x - ctr p Q))
    {y : Plane} (hy : y ∈ support p X) (hd : ‖y-ctr p Q‖ ≤ 24*p.L/2^Q.1) :
    Good (r.spacing j) (r.a.tol j) (support p X) y := by
  obtain ⟨a,ha,he⟩ := support_wrap hy
  obtain ⟨v,hv⟩ := (p.wrap_spec y).2
  have hk : p.wrap y ∉ fixed r j p X := by
    intro bad
    have h := (st _ bad).trans_le (nearest p _ _ v)
    rw [← hv] at h
    have e := h.trans_le (gauge_bound p _)
    have t : 32*p.L/2^Q.1 = (4/3)*(24*p.L/2^Q.1) := by ring
    linarith
  apply unwrapped_good hy
  rw [← he]
  by_contra bad
  apply hk
  rw [← he]
  exact (selections_ok (γ := 1) hx).1 a ha bad a ha (by
    rw [p.sep_self]; exact mul_nonneg (by positivity) (spacing_pos hx).le)

end Orient.Concrete.Code
