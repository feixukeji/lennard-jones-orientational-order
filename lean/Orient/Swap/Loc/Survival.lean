import Orient.Swap.Loc.Bounds

/-! All roots charged to the prescribed boundary. In particular a zero bit
costs at most its wall energy even when the gate is only partially open. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {U : Correction} {j k : ℕ} {p : Period} {ν : Channel}
  {A X I : Cloud} {x : Plane × Bits}

lemma tests_card (m : ℕ) : (tests m).length ≤ 60 := by
  by_cases e : m = 1 <;> simp [tests,e,List.finRange_succ]

lemma args_card (p : Period) (X : Cloud) (x : Plane) (k : ℕ) :
    ((run a U).args p X x k).length ≤ 60 := by
  change (List.map _ (lengths _ 0 k)).length ≤ 60
  simpa only [lengths,List.length_map] using tests_card (2^k)

lemma bit_lower (hr : 0 < (a.R j:ℝ)) (no : k ∉ x.2)
    (margin : 0 < (run a U).gate p X x.1 k →
      ∀ z ∈ (run a U).args p X x.1 k, z ≤ 1-1/(4*a.R j)) :
    Real.exp (-(60*(4*(a.R j:ℝ))^8)) ≤ (run a U).bit p X x k := by
  let r := run a U
  have gate : r.gate p X x.1 k ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  rw [Run.bit,ite_eq_right no]
  rcases gate.1.eq_or_lt with e|g
  · rw [← e,zero_mul,sub_zero]
    exact Real.exp_le_one_iff.mpr (by simp)
  let zs := r.args p X x.1 k
  have h := survival_margin (by positivity : 0 < (1:ℝ)/(4*a.R j)) zs (margin g)
  have size : (zs.length:ℝ) ≤ 60 := by exact_mod_cast args_card (a := a) (U := U) p X x.1 k
  have l : Real.exp (-(60*(4*(a.R j:ℝ))^8)) ≤ r.survival p X x.1 k := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    rw [one_div,one_div,inv_pow,inv_inv,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right size (by positivity))
  have u : r.survival p X x.1 k ≤ 1 := (survive _).2
  exact l.trans (le_sub_comm.mpr (mul_le_of_le_one_left (sub_nonneg.mpr u) gate.2))

def WallRoom (r : Run) (j : ℕ) (p : Period) (X I : Cloud) :=
  ∀ x ∈ I, ∀ k ≤ r.a.topBit j, 0 < r.gate p X x.1 k →
    ∀ z ∈ r.args p X x.1 k, z ≤ 1-1/(4*r.a.R j)

lemma bits_lower (s : RefillScale a) (n : Numeric a)
    (cnt : I.card ≤ (a.R j)^3) (off : ∀ x ∈ I, ∀ k ≤ a.topBit j, k ∉ x.2)
    (m : WallRoom (run a U) j p X I) :
    Real.exp (-((a.R j:ℝ)^13)) ≤ (run a U).bits j p X I := by
  have hr := s.one n j
  have big := s.large.trans (radius_ge n j)
  have card : (I.card:ℝ) ≤ (a.R j:ℝ)^3 := by exact_mod_cast cnt
  obtain ⟨b,c⟩ := bit_count hr
  have bits : ((a.topBit j+1:ℕ):ℝ) ≤ a.R j := Nat.cast_le.mpr (b.trans c)
  let d := -(60*(4*(a.R j:ℝ))^8)
  let T := Finset.range (a.topBit j+1)
  calc
    _ ≤ ∏ _x ∈ I, ∏ _k ∈ T, Real.exp d := by
      rw [Finset.prod_const,Finset.prod_const,Finset.card_range,← Real.exp_nat_mul,
        ← Real.exp_nat_mul,Real.exp_le_exp]
      unfold d
      rw [mul_neg,mul_neg,neg_le_neg_iff]
      calc
        _ ≤ (a.R j:ℝ)^3 * (a.R j * (60*(4*(a.R j:ℝ))^8)) := by gcongr
        _ = (a.R j:ℝ)^12 * (60*4^8) := by ring
        _ ≤ (a.R j:ℝ)^13 := by
          rw [pow_succ _ 12]
          gcongr
          linarith
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
      intro x hx
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k hk => ?_
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact bit_lower (zero_lt_one.trans_le hr) (off x hx k h) (m x hx k h)

lemma retained_zero {l : ℕ → ℝ} (hη : 0 < a.η) (pos : 0 < old a l j p ν A)
    (hx : x ∈ retained a j p ν) (hk : k ≤ a.topBit j) : k ∉ x.2 := by
  obtain ⟨Y,good⟩ := old_completion pos
  obtain ⟨xc,v,vb,_,e⟩ := Finset.mem_filter.mp hx
  have hv : v ∈ patch (a.R j) true := by
    obtain ⟨lo,hi⟩ := vb
    exact in_patch (by omega) (by omega)
  obtain ⟨y,hy,eq,_,hyb⟩ := good.2.2.2.2.2.2.1 v (in_extended hv)
  rw [good.2.2.2.2.2.1 v vb,e] at eq
  have dy : y.1 ∈ p.domain := by
    rcases Finset.mem_union.mp hy with h|h
    · exact (good.2.2.2.2.1 y h).1
    exact (good.2.2.2.1 y h).1
  have same : y.1 = x.1 := by
    rw [← wrap_liftAt ν.1 dy,eq,wrap_liftAt _ (good.2.2.2.2.1 _ xc).1]
  have yx : y = x := by
    by_contra ne
    have b := (good.1 _ hy _ (Finset.mem_union_left A xc) ne).trans_le (sep_norm ..)
    rw [same,sub_self,norm_zero] at b
    exact hη.not_ge b.le
  subst y
  exact fun h => (hyb hv k h).not_ge hk

lemma band_near {l : ℕ → ℝ} {o : Bool} {v : Lattice} (hr : 0 < a.R j)
    (pos : 0 < weight a l j p ν A o) (hv : v ∈ band a j) :
    ‖liftAt p ν.1 (ν.2.2 v)-ν.1‖ ≤ 2*K₀ a*a.R j := by
  have mem : v ∈ (patch (a.R j) o).filter (· ∈ band a j) := by
    refine Finset.mem_filter.mpr ⟨?_,hv⟩
    obtain ⟨lo,hi⟩ := hv
    cases o <;> simp only [patch,Concrete.box,Finset.mem_filter,Finset.mem_product,
      Finset.mem_Icc,↓reduceIte,Bool.false_eq_true,rad] at lo hi ⊢ <;> omega
  have hk := zero_lt_one.trans_le (K_large a)
  rw [mul_assoc]
  apply cap_support (by positivity)
  intro e
  apply pos.ne'
  unfold weight
  dsimp only
  refine (congrArg (max (0:ℝ)) ((tsum_congr ?_).trans tsum_zero)).trans (max_self _)
  intro Y
  have off : cap (K₀ a*a.R j) ‖Y.val v-ν.1‖ = 0 := by
    rw [Y.property.2.2.2.2.2.1 _ hv,e]
  rw [Finset.prod_eq_zero mem off,zero_mul,zero_mul]

lemma selected_radius {l : ℕ → ℝ} {o : Bool} (hr : 0 < a.R j)
    (pos : 0 < weight a l j p ν A o) (hx : x ∈ A ∪ retained a j p ν) :
    ‖liftAt p ν.1 x.1-ν.1‖ ≤ 2*K₀ a*a.R j := by
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨Y,good⟩ := completion pos
    refine inside_radius (by omega : 0 < 5*a.R j) (good.2.2.2.1 _ h).2 ?_
    intro v hv
    have e := boundary_iff.mp hv
    exact band_near hr pos ⟨e.ge,by omega⟩
  obtain ⟨_,v,hv,_,e⟩ := Finset.mem_filter.mp h
  rw [← e]
  exact band_near hr pos hv

lemma root_count (s : RefillScale a) (n : Numeric a) (v : a.Valid) {l : ℕ → ℝ}
    {o : Bool} (pos : 0 < weight a l j p ν A o) :
    (A ∪ retained a j p ν).card ≤ (a.R j)^3 := by
  let I := A ∪ retained a j p ν
  obtain ⟨_,good⟩ := completion pos
  have sub : I ⊆ ν.2.1 ∪ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
  have dom : ∀ x ∈ I, x.1 ∈ p.domain := by
    intro x hx
    rcases Finset.mem_union.mp (sub hx) with h|h
    · exact (good.2.2.2.2.1 _ h).1
    exact (good.2.2.2.1 _ h).1
  have hs : separated p a.η I := fun _ hx _ hy => good.1 _ (sub hx) _ (sub hy)
  have hk := zero_lt_one.trans_le (K_large a)
  change I.card ≤ _
  rw [← Finset.card_image_of_injOn (up_inj (z := ν.1) dom)]
  refine s.card n v (z := ν.1) (up_sep hs ν.1) ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact (selected_radius (Nat.cast_pos.mp (zero_lt_one.trans_le (s.one n j))) pos hy).trans
    (by gcongr; norm_num)

end Orient.Swap
