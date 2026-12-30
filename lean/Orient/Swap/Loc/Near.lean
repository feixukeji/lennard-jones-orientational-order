import Orient.Swap.Loc.Band
import Orient.Swap.Loc.Winding

/-! Geometric estimates in the fitted frame. -/
noncomputable section
open LJ LJ.Local Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
  {e : Seam} {v w : Lattice} {l : ℝ}

def smallDisp (R : ℕ) (l : ℝ) := l*R/1000

structure BandSize (a : Params) (j : ℕ) (l : ℝ) : Prop where
  big : 1000 ≤ a.R j
  active : 32*a.scale j ≤ a.R j
  pos : 0 < l
  upper : 30*(1+l) ≤ K₀ a
  small : a.C*root8 (a.R j) ≤ smallDisp (a.R j) l

lemma band_size (w : Window) : ∀ᶠ a in table w, Numeric a → a.Valid →
    ∀ U j, (run a U).Spaced j → BandSize a j ((run a U).spacing j) := by
  have cold : ∀ᶠ a in table w, (1000*a.C^2)^8 ≤ a.β := by
    apply table_iff.mpr
    refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => .of_forall fun h => ?_
    filter_upwards [eventually_ge_atTop ((1000*(h 23)^2)^8)] with β hb
    exact fun _ _ => hb
  filter_upwards [cold,refill_scale w] with a hb rs
  intro n v U j sp
  let r := root8 (a.R j)
  let l := (run a U).spacing j
  have cp := n.big
  have p : 1000*a.C^2 ≤ r := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0)
    (by unfold r root8; positivity) ((hb.trans (radius_ge n j)).trans_eq (root8_pow _).symm)
  have r₁ : 1000 ≤ r := by nlinarith
  have r₂ : 1 ≤ r := by linarith
  have lp : 0 < l := (spacing_range v sp (le_refl j)).1
  have h : 1 ≤ a.C*l := n.pos _ (sp.1 j le_rfl).1
  refine ⟨?_,?_,lp,?_,?_⟩
  · exact_mod_cast (show (1000:ℝ) ≤ a.R j from (by norm_num : (1000:ℝ) ≤ 10^10).trans
      (rs.large.trans (radius_ge n j)))
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul (by nlinarith : 32 ≤ root8 (a.R j)^2)
      (scale_root8 rs n (le_refl (a.topBit j))) (by positivity) (by positivity)).trans_eq
      (by rw [← pow_add,root8_pow])
  · have u : l ≤ Gen.spacing a.w.m a.w.n :=
      Exp.ell_le (Concrete.hn a.w) a.w.hm (v.2.2.2.1.le.trans (sp.1 j le_rfl).1.1)
    unfold K₀
    linarith
  have u : 1000*a.C ≤ l*r^7 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < a.C)
    have t := p.trans (le_self_pow₀ r₂ (by decide : 7 ≠ 0))
    linarith [mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans r₂) 7)]
  unfold smallDisp
  rw [← root8_pow (a.R j)]
  change a.C*r ≤ l*r^8/1000
  linarith [mul_le_mul_of_nonneg_right u (zero_le_one.trans r₂)]

lemma BandSize.unit (s : BandSize a j l) : l ≤ smallDisp (a.R j) l := by
  have b : 1000 ≤ (a.R j:ℝ) := by exact_mod_cast s.big
  unfold smallDisp
  linarith [mul_le_mul_of_nonneg_left b s.pos.le]

def deep (R : ℕ) (w : Lattice) := 11*R ≤ 8*rad w ∧ 8*rad w ≤ 39*R

lemma deep_mid (s : BandSize a j l) (h : midRoot (a.R j) v) (g : hex w ≤ 4*a.scale j) :
    deep (a.R j) (v+w) := by
  have b := s.active
  simp only [midRoot,deep,rad,hex,Prod.fst_add,Prod.snd_add] at h g ⊢
  omega

lemma in_supplied {R : ℕ} {o t : Bool} (lo : R ≤ rad v) (hi : rad v < 5*R) :
    v ∈ supplied R o t := by
  have h := Finset.mem_filter.mp (annulus_mem.mpr ⟨lo,hi⟩)
  exact Finset.mem_filter.mpr ⟨h.1,Or.inr lo,Or.inr hi⟩

lemma deep_mem {R : ℕ} {o t : Bool} (h : deep R v) (hr : 0 < R) :
    v ∈ supplied R o t := by
  obtain ⟨_,_⟩ := h
  exact in_supplied (by omega) (by omega)

lemma hex_lower (_hl : 0 < l) (v : Lattice) : 0.85*l*hex v ≤ ‖triPoint l v‖ := by
  have h : 0.85^2*(hex v:ℝ)^2 ≤ (OAI.SharpPlanar.hexNat v : ℝ) := by
    rw [hexNat_cast,hex,rad,Nat.cast_max,Nat.cast_max]
    simp only [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_add]
    rcases max_choice (|(v.1:ℝ)|) (|(v.2:ℝ)|) with h|h <;> rw [h] <;>
      simp only [max_def] <;> split <;> rw [sq_abs] <;>
      nlinarith [sq_nonneg ((v.1:ℝ)-v.2),sq_nonneg ((v.1:ℝ)+2*v.2),
        sq_nonneg (2*(v.1:ℝ)+v.2)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_triPoint_sq]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg l)]

lemma seam_near (s : BandSize a j ((run a U).spacing j)) (c : a.Cold)
    (he : e ∈ (run a U).seams j p ν) (hv : v ∈ supplied (a.R j) e.oldCore e.periodic) :
    let l := (run a U).spacing j
    ‖seamField (run a U) j p ν e v - motion (a.R j) l p ν v‖ ≤ smallDisp (a.R j) l := by
  intro l
  have b := Real.sqrt_pos.mpr c.1
  have u : ‖e.field v‖ ≤ a.C*Real.sqrt a.β*root8 (a.R j) := he.1.2.2.2.2.2.1 v hv
  change ‖physical a j l p ν e.field v - _‖ ≤ _
  rw [physical,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
    LinearIsometryEquiv.norm_map,inv_mul_le_iff₀ b]
  exact u.trans ((by ring : a.C*Real.sqrt a.β*root8 (a.R j) =
    Real.sqrt a.β*(a.C*root8 (a.R j))).le.trans (mul_le_mul_of_nonneg_left s.small b.le))

end Orient.Swap
