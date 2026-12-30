import Order.BulkTransfer

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

theorem drift_cutoff {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params} {M n : ℕ}
    (G : Net b p y l a.analytic) (hl : 0 < l) (hp : p.L = M*l) (hb : 1 ≤ listRadius a)
    (scale : 5 ≤ listRadius a*l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (width : p.L ≤ 16*2^n) :
    ∀ᶠ L : ℕ in atTop, ∀ U θ z,
      G.offsetPairs a θ (pairDomain l n) z = G.offsetPairs a θ (offsets (L/4:ℝ)) z ∧
      G.offsetLists a U θ (n+1) z =
        ∑ k ∈ Mod.levels a L, ∑ s ∈ G.core (listRadius a) k, G.listOffset a U θ k s z := by
  have upper (s : G.Sites) : G.distance s*l ≤ 32*2^n := by
    have h : G.distance s ≤ 2*M := (depth_upper hl hp pin fixed _).2
    refine (mul_le_mul_of_nonneg_right h hl.le).trans ?_
    rw [mul_assoc,← hp]
    linarith only [width]
  have pos : 0 < (2:ℝ)^n := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2:ℝ)^n/(2*l)*4)),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*listRadius a*(2:ℝ)^(n+1)))] with L large room
  have pairs : pairDomain l n ⊆ offsets (L/4:ℝ) := by
    intro v hv
    obtain ⟨ne,le⟩ := (offsets_iff _ _).mp hv
    exact (offsets_iff _ _).mpr ⟨ne,le.trans ((le_div_iff₀ (by norm_num)).mpr large)⟩
  have levels : range (n+1) ⊆ Mod.levels a L := by
    intro k hk
    have lt := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (mem_range.mp hk)
    exact (mem_filter.mp ((Mod.short_index hb room k).mpr lt)).1
  intro U θ z
  constructor
  · unfold offsetPairs
    refine sum_subset pairs fun v hv out => ?_
    have far : (2:ℝ)^n/(2*l) < ‖pt v‖ := lt_of_not_ge fun le =>
      out ((offsets_iff _ _).mpr ⟨((offsets_iff _ _).mp hv).1,le⟩)
    have empty : G.deepSet v = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      have deep : 500*‖pt v‖ ≤ G.distance s := (mem_filter.mp hs).2
      linarith only [upper s,mul_le_mul_of_nonneg_right deep hl.le,
        (div_lt_iff₀ (by positivity)).mp far,pos]
    rw [empty,sum_empty]
  unfold offsetLists
  refine sum_subset levels fun k _ out => ?_
  have big : (2:ℝ)^n ≤ 2^k :=
    pow_le_pow_right₀ (by norm_num) (by rw [mem_range] at out; omega)
  have empty : G.core (listRadius a) k = ∅ := by
    refine eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_product.mp hs).1
    have deep : listDepth (listRadius a) l * 2^k ≤ G.distance s*l := by
      have : Nonempty ↥b.K := ⟨⟨pin.choose,pin.choose_spec⟩⟩
      rw [distance,← eq,G.ext.positions,depth,div_mul_cancel₀ _ hl.ne']
      refine le_ciInf fun x => le_of_not_gt fun near => ?_
      exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,x.val,x.property,near⟩)
    unfold listDepth at deep
    linarith only [upper s,deep,big,pos,
      mul_le_mul_of_nonneg_right scale (by positivity : 0 ≤ (2:ℝ)^k)]
  rw [empty,sum_empty]

end Orient.Vib.Pinned.Net
