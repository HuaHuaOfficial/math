import ReciprocalSums.Descent.SplitPrimes.Orbit

/-! Fractional valuations distinguish all columns of a
rational power-basis expansion. No freeness hypothesis on the
translation action is needed: a repeated conjugate would give an
impossible rational 2-adic norm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius IntermediateField IsUltrametricDist
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {n p:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂}
    {v:cutGroup χ→M n} {x:M n→AA} {X Y:M n→K₂} {r:ℝ}

theorem rat_gap {z:K₂} (hz:z ∈ Set.range (algebraMap ℚ_[2] K₂))
    (ha:‖z‖<1) : ‖z‖≤1/2 := by
  obtain ⟨x,rfl⟩ := hz
  have he : ‖algebraMap ℚ_[2] K₂ x‖=‖x‖ := PadicComplex.norm_extends' 2 x
  rw [he] at ha ⊢
  let u:ℤ_[2] := ⟨x,ha.le⟩
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd u).mp ha
  change ‖u‖≤1/2
  rw [hy,norm_mul]
  have hn : ‖(2:ℤ_[2])‖=1/2 := by simpa using PadicInt.norm_p (p:=2)
  rw [Nat.cast_ofNat,hn]
  exact mul_le_of_le_one_right (by norm_num) y.property

theorem Moving.unique (hx:Moving v x) (hd:Cuts (-(p:ℚ)) χ)
    (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hu:∀t,‖ρ (x t)‖^(2^n:ℕ)=1/2) : Function.Injective x := by
  let s := Finset.univ.image x
  have hs₀ : 0<s.card := Finset.card_pos.mpr ⟨x 0, Finset.mem_image.mpr
    ⟨0,Finset.mem_univ _,rfl⟩⟩
  have hmem : (∏ z∈s,z) ∈ cutField χ := by
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    let γ:cutGroup χ := ⟨g,hg⟩
    have he : s.image g=s := by
      ext w
      constructor
      · intro hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(hx γ t).symm⟩
      · intro hw
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_image.mpr ⟨x (t-v γ),Finset.mem_image.mpr
          ⟨_,Finset.mem_univ _,rfl⟩,?_⟩
        exact (hx γ _).trans (congrArg x (sub_add_cancel _ _))
    rw [map_prod]
    exact (Finset.prod_image (f:=fun z:AA=>z) (s:=s) g.injective.injOn).symm.trans
      (by rw [he])
  have hrat := cut_dyadic (ρ:=ρ) hd hs hmem
  have hp : ‖ρ (∏ z∈s,z)‖^(2^n:ℕ)=(1/2:ℝ)^s.card := by
    rw [map_prod,norm_prod,←Finset.prod_pow]
    refine (Finset.prod_congr rfl (g:=fun _=>1/2) ?_).trans (Finset.prod_const _)
    intro z hz
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz
    exact hu t
  have h₁ : ‖ρ (∏ z∈s,z)‖<1 := by
    apply lt_of_pow_lt_pow_left₀ (2^n:ℕ) zero_le_one
    rw [hp,one_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hs₀.ne'
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (rat_gap hrat h₁) (2^n:ℕ)
  rw [hp] at h₂
  have h₃ : 2^n ≤ s.card :=
    le_of_not_gt fun hh=>not_lt_of_ge h₂
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hh)
  have hcard : s.card = (Finset.univ:Finset (M n)).card := by
    exact le_antisymm Finset.card_image_le (by simpa only
      [Finset.card_univ, M, ZMod.card] using h₃)
  have hinj := (Finset.card_image_iff (f:=x) (s:=Finset.univ)).mp hcard
  exact fun _ _ h=>hinj (Finset.mem_univ _) (Finset.mem_univ _) h

structure Scale (n:ℕ) (r:ℝ) : Prop where
  pos : 0<r
  pow : r^(2^n:ℕ)=1/2

theorem Scale.lt (s:Scale n r) : r<1 := by
  apply lt_of_pow_lt_pow_left₀ (2^n:ℕ) zero_le_one
  rw [s.pow,one_pow]
  norm_num

theorem Scale.down (s:Scale n r) {i j:ℕ} (h:i<j) : r^j<r^i :=
  pow_lt_pow_right_of_lt_one₀ s.pos s.lt h

theorem Scale.larger (s:Scale n r) {i:ℕ} (h:i<2^n) : 1/2<r^i :=
  by simpa only [s.pow] using s.down h

theorem Scale.sep (s:Scale n r) {i j:ℕ} (hij:i<j) (hj:j<2^n)
    {c d:K₂} (hc:c∈Set.range (algebraMap ℚ_[2] K₂))
    (hd:d∈Set.range (algebraMap ℚ_[2] K₂)) (hf:d≠0) :
    ‖c‖*r^i ≠ ‖d‖*r^j := by
  intro he
  have hp : 0<r^i := pow_pos s.pos _
  have hq : ‖c/d‖=r^(j-i) := by
    rw [norm_div,div_eq_iff (norm_ne_zero_iff.mpr hf)]
    apply mul_right_cancel₀ hp.ne'
    rw [he,mul_right_comm,mul_comm _ ‖d‖,←pow_add,Nat.sub_add_cancel hij.le]
  have hmem : c/d∈Set.range (algebraMap ℚ_[2] K₂) := by
    obtain ⟨c,rfl⟩ := hc
    obtain ⟨d,rfl⟩ := hd
    exact ⟨c/d,map_div₀ _ _ _⟩
  exact (s.larger (show j-i<2^n by omega)).not_ge
    (hq ▸ rat_gap hmem (by rw [hq];exact pow_lt_one₀ s.pos.le s.lt (by omega)))

theorem sum_below {I:Type} (S:Finset I) (f:I→K₂) {c:ℝ} (hc:0≤c)
    (h:∀ i∈S, ‖f i‖≤c) : ‖∑i∈S,f i‖≤c := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hc
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))

theorem sum_peak (S:Finset ℕ) (f:ℕ→K₂)
    (h:∀ i∈S,∀j∈S,i<j→f j≠0→‖f i‖≠‖f j‖) :
    (∀i∈S, ‖f i‖≤‖∑i∈S,f i‖) ∧
    (S.Nonempty→∃i∈S,‖f i‖=‖∑i∈S,f i‖) := by
  by_cases he:S.Nonempty
  · obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image S (fun i=>‖f i‖) he
    suffices hz : ‖∑i∈S,f i‖=‖f j‖ from
      ⟨fun i hi=>(hj' i hi).trans hz.ge,fun _=>⟨j,hj,hz.symm⟩⟩
    by_cases h₀:f j=0
    · exact le_antisymm (sum_below S f (norm_nonneg _) hj') (by rw [h₀,norm_zero];positivity)
    rw [←Finset.add_sum_erase _ _ hj]
    by_cases h₁:(S.erase j).Nonempty
    · obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image _ (fun i=>‖f i‖) h₁
      obtain ⟨hne,hi₀⟩ := Finset.mem_erase.mp hi
      have hlt : ‖f i‖<‖f j‖ := by
        refine lt_of_le_of_ne (hj' i hi₀) ?_
        rcases lt_or_gt_of_ne hne with h₂|h'
        · exact h i hi₀ j hj h₂ h₀
        · by_cases hi₂:f i=0
          · rw [hi₂,norm_zero]
            exact (norm_pos_iff.mpr h₀).ne
          · exact (h j hj i hi₀ h' hi₂).symm
      have ht := (sum_below _ f (norm_nonneg _) hi').trans_lt hlt
      rw [norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h₁,Finset.sum_empty,add_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

theorem RationalChart.parts (hc:RationalChart X Y)
    (hi:Function.Injective X) (hX:∀t,‖X t‖=r) (s:Scale n r) (t:M n) :
    Y t = ∑ i∈Finset.range (2^n), (chartPoly X Y).coeff i*(X t)^i ∧
    (∀i:ℕ,i<2^n → ‖(chartPoly X Y).coeff i‖*r^i≤‖Y t‖) ∧
    (∃i:ℕ,i<2^n ∧ ‖(chartPoly X Y).coeff i‖*r^i=‖Y t‖) := by
  let c := fun i=>(chartPoly X Y).coeff i
  have he : Y t=∑ i∈Finset.range (2^n),c i*(X t)^i := by
    have hd : (chartPoly X Y).natDegree<2^n := by
      by_cases hzero:chartPoly X Y=0
      · rw [hzero,Polynomial.natDegree_zero]; positivity
      rw [Polynomial.natDegree_lt_iff_degree_lt hzero]
      simpa only [M,Finset.card_univ,ZMod.card,chartPoly] using
        (Lagrange.degree_interpolate_lt (s:=Finset.univ) Y hi.injOn)
    change Y t=∑i∈Finset.range (2^n),(chartPoly X Y).coeff i*(X t)^i
    rw [← Polynomial.eval_eq_sum_range' hd (X t)]
    exact (Lagrange.eval_interpolate_at_node Y hi.injOn (Finset.mem_univ _)).symm
  have h := sum_peak (Finset.range (2^n)) (fun i=>c i * (X t)^i)
    (fun i _ j hj hij hf=>by
      rw [norm_mul,norm_mul,norm_pow,norm_pow,hX]
      exact s.sep hij (Finset.mem_range.mp hj) (hc i) (hc j)
        (left_ne_zero_of_mul hf))
  rw [←he] at h
  refine ⟨he,fun i hi₁=>?_,?_⟩
  · simpa only [norm_mul,norm_pow,hX,c] using h.1 i (Finset.mem_range.mpr hi₁)
  · obtain ⟨i,hi₀,hf⟩ := h.2 ⟨0,Finset.mem_range.mpr (by positivity)⟩
    exact ⟨i,Finset.mem_range.mp hi₀,by simpa only [norm_mul,norm_pow,hX,c] using hf⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
