import Orient.Swap.Str.Tiling

/-! Uniform geometry of the two strips, including rounding down at the
last level and the gaps in which the transfers are pure. -/
noncomputable section
open Set Filter Orient.Concrete
open scoped Topology Classical
namespace Orient.Swap.Str

variable {R k n : ℕ} {a : Params} {j : ℕ}

lemma grow (C d : ℕ) : ∀ᶠ r : ℕ in atTop, C*(1+12*Nat.clog 2 r)^d ≤ r := by
  have small := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)).const_mul
    ((C:ℝ)*13^d)
  rw [mul_zero] at small
  obtain ⟨m,hm⟩ := eventually_atTop.mp (small.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)))
  filter_upwards [eventually_gt_atTop ((2:ℕ)^m),eventually_gt_atTop (1:ℕ)] with r hr h
  let t := Nat.clog 2 r
  have lt : m < t := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hr
  have l : 2^(t-1) < r := Nat.pow_pred_clog_lt_self (by decide) h
  have y := hm t lt.le
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)] at y
  have g : 2*(C*(13*t)^d) < 2^t := by
    exact_mod_cast (show 2*((C:ℝ)*(13*t)^d) < 2^t by rw [mul_pow]; linarith)
  have e : 2^t = 2*2^(t-1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' (by omega : 1 ≤ t)]
    rw [pow_add,pow_one]
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by change 1+12*t ≤ 13*t; omega) d)).trans
    (by omega)

lemma all_levels (w : Window) (d : ℕ) (C : ℕ → ℕ) :
    ∀ᶠ a in table w, Numeric a → ∀ j k, k ≤ last a j → C a.Nstar*(1+k)^d ≤ a.R j := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => .of_forall fun f => ?_
  obtain ⟨m,hm⟩ := eventually_atTop.mp (grow (C ⌈f 12⌉₊) d)
  filter_upwards [eventually_ge_atTop (m:ℝ)] with β hb
  intro t _ num j k hk
  let A := sample w q η L Ct ct f β t
  have h : m ≤ A.R j := by
    have a : 1 ≤ β := by
      have u : 2*A.C ≤ β := num.cold
      have p : 1 ≤ A.C := num.big
      linarith
    have b : β^2 ≤ (A.R j:ℝ) := initial_le num j
    exact_mod_cast (show (m:ℝ) ≤ A.R j by nlinarith)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hk 1) d)).trans
    (hm (A.R j) h)

lemma depth_succ (R n : ℕ) : depth R (n+1) = depth R n+3*width R (n+1) := by
  rw [depth,depth,Finset.sum_Ico_succ_top (by omega : 1 ≤ n+1),mul_add]

lemma depth_small (R n : ℕ) : 20*depth R n ≤ 3*R := by
  suffices t : 20*(n+1)*depth R n ≤ 3*R*n by
    nlinarith
  induction n with
  | zero => simp [depth]
  | succ n ih =>
    rw [depth_succ]
    have g : width R (n+1)*(20*(1+(n+1))^2) ≤ R := Nat.div_mul_le_self _ _
    apply le_of_mul_le_mul_left _ (by omega : 0 < n+1)
    nlinarith only [Nat.mul_le_mul_left (n+2) ih,Nat.mul_le_mul_left 3 g,
      Nat.zero_le (60*(n+2)*width R (n+1))]

lemma bounds (R n : ℕ) :
    let w := width R (n+1)
    let i := strip R (n+1) false
    let o := strip R (n+1) true
    2*R ≤ i.1 ∧ i.2+w+depth R n = 3*R ∧
      o.1 = 4*R+depth R n+w ∧ o.2 ≤ 5*R ∧ i.2 ≤ o.1 := by
  have e := depth_small R (n+1)
  rw [depth_succ] at e
  simp only [strip,depth,Bool.false_eq_true,↓reduceIte] at e ⊢
  refine ⟨?_,?_,trivial,?_,?_⟩ <;> omega

lemma band_in (side : Bool) : bandAt R (n+1) side ⊆ region R (n+1) := by
  intro v hv
  obtain ⟨a,b⟩ := mem_ann.mp hv
  rw [region,Finset.mem_filter,annulus_mem,depth_succ]
  have d := depth_small R (n+1)
  rw [depth_succ] at d
  cases side <;> simp only [strip,depth,Bool.false_eq_true,↓reduceIte] at a b d ⊢ <;> omega

def strips (R k : ℕ) (both : Bool) :=
  if both then bandAt R k false ∪ bandAt R k true else bandAt R k true

lemma strips_in (both : Bool) : strips R (n+1) both ⊆ region R (n+1) := by
  unfold strips
  split
  · exact Finset.union_subset (band_in _) (band_in _)
  exact band_in _

lemma strips_card (hr : 0 < R) (both : Bool) :
    (strips R (n+1) both).card ≤ 80*R*width R (n+1) := by
  have s (side : Bool) : (bandAt R (n+1) side).card ≤ 40*R*width R (n+1) := by
    obtain ⟨i,j,k,l,m⟩ := bounds R n
    let d := strip R (n+1) side
    have e : d.2 = d.1 + width R (n+1) := rfl
    have p : 0 < d.1 ∧ d.2 ≤ 5*R := by cases side <;> unfold d <;> omega
    refine (ann_count p.1 (by omega : d.1 ≤ d.2)).trans ?_
    rw [e,Nat.add_sub_cancel_left]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold strips
  split
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add (s _) (s _)).trans_eq (by ring))
  exact (s true).trans (Nat.mul_le_mul_right _ (by omega))

lemma mesh_pos (np : 0 < a.Nstar)
    (big : 20*a.Nstar*(1+k)^4 ≤ R) : 0 < mesh a R k := by
  have e : 0 < a.Nstar*(1+k)^2 := by positivity
  have d : 0 < 20*(1+k)^2 := by positivity
  rw [mesh,Nat.div_pos_iff,and_iff_right e]
  rw [width,Nat.le_div_iff_mul_le d]
  exact le_trans (le_of_eq (by ring)) big

theorem tiled (both : Bool) (hh : 0 < mesh a R (n+1)) :
    Tiled (rectangles a R (n+1)) (mesh a R (n+1)) (strips R (n+1) both) := by
  obtain ⟨i,j,k,l,m⟩ := bounds R n
  have h := mesh_le a R (n+1)
  have d := depth_small R (n+1)
  rw [depth_succ] at d
  unfold strips
  split
  · exact tile_pair hh (by omega) m
  exact tile_band true hh (by omega)

theorem strip_uniform (w : Window) :
    ∀ᶠ a in table w, Numeric a → ∀ j n, n+1 ≤ last a j → ∀ both,
      0 < mesh a (a.R j) (n+1) ∧ Tiled (rectangles a (a.R j) (n+1))
        (mesh a (a.R j) (n+1)) (strips (a.R j) (n+1) both) := by
  have pos : ∀ᶠ a in table w, 0 < a.Nstar := by
    apply table_iff.mpr
    refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
    filter_upwards [knobs_large (by decide : 12 < 26) 0] with f hf
    exact .of_forall fun _ _ _ => Nat.ceil_pos.mpr hf
  filter_upwards [pos,all_levels w 4 (fun N => 20*N)] with a p g
  intro n j k le both
  have h := mesh_pos p (g n j _ le)
  exact ⟨h,tiled both h⟩

end Orient.Swap.Str
