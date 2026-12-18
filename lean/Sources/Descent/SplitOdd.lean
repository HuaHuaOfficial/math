import ReceiverSplitScale

/-! RR39c. Signs and the residual dyadic field force the first
non-small digit of a bounded anti-row to have odd weight. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Ray
open Tate Filter AstraSelmer G5.AstraFrob IntermediateField IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {n:ℕ} {r:ℝ} {X Y:M (n+1)→K₂}

theorem rat_one {z:K₂} (hz:z∈Set.range (algebraMap ℚ_[2] K₂)) (h:‖z‖=1) :
    ‖z-1‖≤1/2 := by
  obtain ⟨q,rfl⟩ := hz
  have hq : ‖q‖=1 := (PadicComplex.norm_extends' 2 q).symm.trans h
  let u:ℤ_[2] := ⟨q,hq.le⟩
  obtain ⟨a,ha,hb⟩ := PadicInt.exists_mem_range u
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd] at hb
  have h₁ : a=1 := by
    by_contra hn
    rw [show a=0 by omega,Nat.cast_zero,sub_zero] at hb
    exact hq.not_lt hb
  rw [h₁,Nat.cast_one] at hb
  have h₂ : ‖q-1‖<1 := hb
  rw [←map_one (algebraMap ℚ_[2] K₂),←map_sub]
  exact rat_gap ⟨_,rfl⟩ ((show ‖algebraMap ℚ_[2] K₂ (q-1)‖=‖q-1‖ from PadicComplex.norm_extends' 2 _).trans_lt h₂)

theorem rat_unit {z:K₂} (hz:z∈Set.range (algebraMap ℚ_[2] K₂))
    {i:ℕ} (s:Scale n r) (hi:i<2^n)
    (hu:‖z‖*r^i≤1) : ‖z‖≤1 := by
  by_contra! h
  have hinv:z⁻¹∈Set.range (algebraMap ℚ_[2] K₂) := by
    obtain ⟨q,rfl⟩ := hz
    exact ⟨q⁻¹,map_inv₀ _ _⟩
  have hh := rat_gap hinv (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ h)
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ (by linarith:0<‖z‖)] at hh
  rw [mul_comm] at hh
  exact (hh.trans_lt (mul_lt_mul_of_pos_left (s.larger hi) (by linarith:0<‖z‖))).not_ge hu

theorem RationalChart.even_zero (hc:RationalChart X Y)
    (hi:Function.Injective X) (hX:∀t,‖X t‖=r) (s:Scale (n+1) r)
    (h₀:ReverseSign X) (h₁:ReverseSign Y)
    (i:ℕ) (hi₀:i<2^(n+1)) (hie:Even i) : (chartPoly X Y).coeff i=0 := by
  let a := fun j=>(chartPoly X Y).coeff j
  let c := fun j=>a j*(1+(-1:K₂)^j)
  have hrat (j:ℕ) : c j ∈ Set.range (algebraMap ℚ_[2] K₂) := by
    obtain ⟨q,hq⟩ := hc j
    refine ⟨q*(1+(-1:ℚ_[2])^j),?_⟩
    simp only [map_mul,map_add,map_one,map_pow,map_neg,c,a,hq]
  have he : ∑j∈Finset.range (2^(n+1)),c j*X 0^j=0 := by
    have h := (hc.parts hi hX s (0+2^n)).1
    rw [h₀,h₁] at h
    calc
      _ = (∑j∈Finset.range (2^(n+1)),a j*X 0^j) +
          ∑j∈Finset.range (2^(n+1)),a j*(-X 0)^j := by
        rw [←Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _=>?_)
        dsimp only [c]
        rw [neg_pow]; ring
      _ = Y 0 + -Y 0 := congrArg₂ (·+·) (hc.parts hi hX s 0).1.symm h.symm
      _ = 0 := by simp
  have hp := (sum_peak (Finset.range (2^(n+1))) (fun j=>c j * X 0^j) (fun j _ l hl hjl hf=>by
    rw [norm_mul (c j),norm_mul (c l),norm_pow,norm_pow,hX]
    exact s.sep hjl (Finset.mem_range.mp hl) (hrat j) (hrat l)
      (left_ne_zero_of_mul hf))).1 i (Finset.mem_range.mpr hi₀)
  rw [he,norm_zero] at hp
  have hp' := norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  have hz : X 0≠0 := norm_ne_zero_iff.mp (by rw [hX];exact s.pos.ne')
  have hc₀ := (mul_eq_zero.mp hp').resolve_right (pow_ne_zero _ hz)
  dsimp only [c,a] at hc₀
  rw [hie.neg_one_pow] at hc₀
  exact (mul_eq_zero.mp hc₀).resolve_right (by norm_num)

theorem RationalChart.front (hc:RationalChart X Y)
    (hi:Function.Injective X) (hX:∀t,‖X t‖=r) (s:Scale (n+1) r)
    (h₀:ReverseSign X) (h₁:ReverseSign Y) (hb:Bdd Y) (hs:¬Small Y) :
    ∃i:ℕ,i<2^(n+1) ∧ Odd i ∧ ∀t,‖Y t‖=r^i := by
  obtain ⟨t,ht⟩ := not_forall.mp hs
  obtain ⟨i,hi₀,he⟩ := (hc.parts hi hX s t).2.2
  have hs₀ : ‖(chartPoly X Y).coeff i‖=1 := by
    apply le_antisymm (rat_unit (hc i) s hi₀ (he.le.trans (hb t)))
    by_contra! h
    apply ht
    rw [←he]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ s.pos.le s.lt.le)).trans
      (rat_gap (hc i) h)
  rw [hs₀,one_mul] at he
  refine ⟨i,hi₀,?_,fun u=>?_⟩
  · exact Nat.not_even_iff_odd.mp fun hv=>by
      rw [hc.even_zero hi hX s h₀ h₁ i hi₀ hv,norm_zero] at hs₀
      norm_num at hs₀
  · have hle := (hc.parts hi hX s u).2.1 i hi₀
    rw [hs₀,one_mul] at hle
    obtain ⟨j,hj,hej⟩ := (hc.parts hi hX s u).2.2
    exact le_antisymm (hej.symm.le.trans
      (((hc.parts hi hX s t).2.1 j hj).trans he.ge)) hle

theorem RationalChart.leading (hc:RationalChart X Y)
    (hi:Function.Injective X) (hX:∀t,‖X t‖=r) (s:Scale (n+1) r)
    (h₀:ReverseSign X) (h₁:ReverseSign Y) {i:ℕ} (hi₀:i<2^(n+1)) (hio:Odd i)
    (hm:∀t,‖Y t‖=r^i) (t:M (n+1)) : ‖Y t-X t^i‖≤r^(i+2) := by
  let c := fun j=>(chartPoly X Y).coeff j
  have hr := s.pos
  have hj₀ (j:ℕ) (hj:j<2^(n+1)) : ‖c j‖ * r^j≤r^i :=
    ((hc.parts hi hX s t).2.1 j hj).trans (hm t).le
  have hunit : ‖c i‖=1 := by
    obtain ⟨j,hj,he⟩ := (hc.parts hi hX s t).2.2
    rw [hm] at he
    have hj' : ‖c j‖=1 := by
      apply le_antisymm (rat_unit (hc j) s hj
        (he.le.trans (pow_le_one₀ hr.le s.lt.le)))
      by_contra! h
      exact (s.larger hi₀).not_ge (he.ge.trans
        ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le s.lt.le)).trans
          (rat_gap (hc j) h)))
    change ‖c j‖*r^j=_ at he
    rw [hj',one_mul] at he
    have eji := (pow_right_strictAnti₀ hr s.lt).injective he
    rwa [←eji]
  have hexp := (hc.parts hi hX s t).1
  rw [hexp]
  calc
    _ = ‖∑j∈Finset.range (2^(n+1)), (c j*X t^j-if j=i then X t^i else 0)‖ := by
      rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hi₀)]
      <;> rfl
    _ ≤ r^(i+2) := by
      apply sum_below _ _ (by positivity)
      intro j hj
      have hj' := Finset.mem_range.mp hj
      split_ifs with h
      · subst j
        rw [←sub_one_mul,norm_mul,norm_pow,hX,pow_add,mul_comm (r^i)]
        have hle : 2 ≤ (2:ℕ)^(n+1) := by
          have hp : 0 < (2:ℕ)^n := by positivity
          rw [pow_succ]
          omega
        have hh := pow_le_pow_of_le_one hr.le s.lt.le hle
        rw [s.pow] at hh
        exact mul_le_mul_of_nonneg_right ((rat_one (hc i) hunit).trans hh) (by positivity)
      rw [sub_zero,norm_mul,norm_pow,hX]
      rcases Nat.even_or_odd j with hj₀'|hjo
      · change ‖(chartPoly X Y).coeff j‖*r^j≤_
        rw [hc.even_zero hi hX s h₀ h₁ j hj' hj₀',norm_zero,zero_mul]
        positivity
      rcases lt_or_gt_of_ne h with hjli|hijl
      · have hz : ‖c j‖<1 := by
          by_contra! h₃
          exact (s.down hjli).not_ge
            ((le_mul_of_one_le_left (by positivity) h₃).trans (hj₀ j hj'))
        calc
          _ ≤ 1/2*r^j := mul_le_mul_of_nonneg_right (rat_gap (hc j) hz) (by positivity)
          _ = r^(2^(n+1)+j) := by rw [pow_add,s.pow]
          _ ≤ _ := pow_le_pow_of_le_one hr.le s.lt.le (by obtain ⟨k,hk⟩:=hjo;omega)
      · exact (mul_le_of_le_one_left (by positivity) (rat_unit (hc j) s hj'
          ((hj₀ j hj').trans (pow_le_one₀ hr.le s.lt.le)))).trans
            (pow_le_pow_of_le_one hr.le s.lt.le
              (by obtain ⟨j',h₃⟩:=hjo;obtain ⟨i',h₄⟩:=hio;omega))

#print axioms RationalChart.even_zero
#print axioms RationalChart.front
#print axioms RationalChart.leading
end DotsCurve.Center.Receiver.CM.AxisPair.Ray



/-! RR39d. The first non-small orbit digit controls every exact
difference. The 'order' is read from Cut, not from a prescribed
leading norm of the old elliptic logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCurve.Center.Receiver.CM.AxisPair.Ray
open Tate Filter AstraSelmer G5.AstraFrob IntermediateField IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {n p:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂}
    {v:cutGroup χ→M (n+1)} {x:M (n+1)→AA} {Y Z:M (n+1)→K₂} {r:ℝ}

structure Pen (ρ:AA→+*K₂) (v:cutGroup χ→M (n+1)) (x:M (n+1)→AA) (r:ℝ)
    : Prop extends Scale (n+1) r where
  move : Moving v x
  inj : Function.Injective x
  mag : ∀t,‖(ρ ∘ x) t‖=r
  rev : ReverseSign (ρ ∘ x)
  chart : ∀{Y:M (n+1)→K₂},Row ρ v Y → RationalChart (ρ ∘ x) Y

theorem Pen.close (d:Pen ρ v x r)
    (hy:Row ρ v Y) (hz:Row ρ v Z) (ha:ReverseSign Y) (hb:ReverseSign Z)
    {i:ℕ} (hi:i<2^(n+1)) (ho:Odd i)
    (h₁:∀t,‖Y t‖=r^i) (h₂:∀t,‖Z t‖=r^i) (t:M (n+1)) :
    ‖Y t-Z t‖≤r^(i+2) := by
  have he := (d.chart hy).leading (ρ.injective.comp d.inj) d.mag d.toScale d.rev ha hi ho h₁ t
  have hf := (d.chart hz).leading (ρ.injective.comp d.inj) d.mag d.toScale d.rev hb hi ho h₂ t
  exact (by
    have h := sub_norm_le he hf
    rwa [sub_sub_sub_cancel_right] at h)

theorem Pen.first (d:Pen ρ v x r) (t:M (n+1)) :
    ‖ρ (x (t+1))-ρ (x t)‖≤r^3 := by
  have ha : ReverseSign (fun u=>(ρ ∘ x) (u+1)) :=
    fun j=>by dsimp only; rw [add_right_comm]; exact d.rev (j+1)
  exact d.close ((d.move.row ρ).turn 1) (d.move.row ρ) ha d.rev (i:=1)
    (one_lt_pow₀ (by decide : (1:ℕ)<2) (Nat.succ_ne_zero n))
    odd_one (fun u=>by rw [d.mag,pow_one]) (fun u=>by rw [d.mag,pow_one]) t

theorem Pen.pow_first (d:Pen ρ v x r) (t:M (n+1)) (i:ℕ) :
    ‖(ρ ∘ x) (t+1)^i-(ρ ∘ x) t^i‖≤r^i*r^2 := by
  have hr := d.pos
  induction i with
  | zero => simp; positivity
  | succ i ih =>
    let a:K₂ := (ρ ∘ x) (t+1)
    let b:K₂ := (ρ ∘ x) t
    change ‖a^(i+1)-b^(i+1)‖≤_
    rw [show a^(i+1)-b^(i+1)=(a^i-b^i)*a+b^i*(a-b) by ring]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul,show ‖a‖=r from d.mag _]
      exact (mul_le_mul_of_nonneg_right ih hr.le).trans_eq (by ring)
    · rw [norm_mul,norm_pow,show ‖b‖=r from d.mag _]
      exact (mul_le_mul_of_nonneg_left (d.first t) (show 0≤r^i by positivity)).trans_eq
        (by ring)

theorem Pen.cost (d:Pen ρ v x r) (hy:Row ρ v Y) (t:M (n+1)) :
    ‖alt 1 Y t‖≤‖Y t‖*r^2 := by
  have ht := (d.chart hy).parts (ρ.injective.comp d.inj) d.mag d.toScale
  change ‖Y (t+1)-Y t‖≤_
  conv_lhs => rw [(ht _).1,(ht _).1,←Finset.sum_sub_distrib]
  apply sum_below _ _ (by positivity)
  intro j hj
  rw [←mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (d.pow_first t j) (norm_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((ht t).2.1 j (Finset.mem_range.mp hj)) (sq_nonneg _)

theorem Pen.advance (d:Pen ρ v x r) (hy:Row ρ v Y) (k:ℕ) (t:M (n+1)) :
    ‖iterGap k Y t‖≤‖Y t‖*r^(2*k) := by
  induction k with
  | zero => simp [diff_zero]
  | succ k ih =>
    rw [diff_succ]
    exact (d.cost (hy.delta k) t).trans
      ((mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans_eq (by rw [mul_assoc,
        ←pow_add, Nat.mul_succ]))

theorem Row.anti (ha:ReverseSign Y) (k:ℕ) : ReverseSign (iterGap k Y) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    intro t
    rw [diff_succ]
    change iterGap k Y (t+2^n+1) - iterGap k Y (t+2^n) = -(iterGap k Y (t+1)-iterGap k Y t)
    rw [add_right_comm t,ih,ih]
    abel

theorem Row.dsub (Y Z:M (n+1)→K₂) (k:ℕ) :
    iterGap k (fun t=>Y t-Z t) = fun t=>iterGap k Y t-iterGap k Z t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diff_succ,ih]
    funext t
    rw [diff_succ,diff_succ]
    dsimp only [alt]; abel

theorem Pen.before (d:Pen ρ v x r) (hy:Row ρ v Y) {i c:ℕ} (hc:c<2^n)
    (hcut:Cut Y c (2^n)) (hm:∀t,‖Y t‖=r^i) : i≤1+2*c := by
  by_contra! hi
  let k := 2^n-1-c
  apply (show ¬Small (iterGap k Y) from fun h => by
    have h' := (hcut k).1 h
    dsimp [k] at h'
    omega)
  intro t
  refine (d.advance hy k t).trans ?_
  rw [hm,←pow_add,←d.pow]
  exact pow_le_pow_of_le_one d.pos.le d.toScale.lt.le
    (by rw [pow_succ];dsimp [k];omega)

theorem Pen.base (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n)) {i:ℕ}
    (hi:i<2^n) (t:M (n+1)) : ‖iterGap i (ρ ∘ x) t‖=r^(1+2*i) := by
  have hcut : Cut (iterGap i (ρ ∘ x)) i (2^n) := fun j=>by
    rw [←diff_add,h _,Nat.add_zero]
  have hs : ¬Small (iterGap i (ρ ∘ x)) := fun he=>
    (not_le_of_gt hi) (by simpa using (h i).1 he)
  obtain ⟨j,hj,ho,hj'⟩ := (d.chart ((d.move.row ρ).delta i)).front
    (ρ.injective.comp d.inj) d.mag d.toScale d.rev (Row.anti d.rev i)
    ((show Bdd (ρ ∘ x) from fun u=>by rw [d.mag];exact d.toScale.lt.le).iterate_gap i) hs
  have hle := d.before ((d.move.row ρ).delta i) hi hcut hj'
  refine le_antisymm ?_ ((pow_le_pow_of_le_one d.pos.le d.toScale.lt.le hle).trans
    (hj' t).ge)
  simpa only [d.mag,pow_add,pow_one] using d.advance (d.move.row ρ) i t

theorem Pen.exact_value (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hy:Row ρ v Y) (ha:ReverseSign Y) (hb:Bdd Y)
    {c:ℕ} (hc:c<2^n) (hcut:Cut Y c (2^n)) (t:M (n+1)) :
    ‖Y t‖=r^(1+2*c) := by
  have hs : ¬Small Y := fun he=>
    (not_le_of_gt hc) (by simpa using (hcut 0).1 he)
  obtain ⟨j,hj,ho,hj'⟩ := (d.chart hy).front (ρ.injective.comp d.inj) d.mag
    d.toScale d.rev ha hb hs
  have hle := d.before hy hc hcut hj'
  obtain ⟨i,hij⟩ := ho
  have he : j=1+2*i := by omega
  have hi : i<2^n := by omega
  have hi' : c=i := by
    by_contra hci
    let k := 2^n-1-i
    have hsmall : Small (iterGap k Y) := (hcut k).2 (by dsimp [k];omega)
    let Z := iterGap i (ρ ∘ x)
    have hz := (d.move.row ρ).delta i
    have hClose : Close (iterGap k Y) (iterGap k Z) := by
      intro u
      have hp := d.advance (hy.sub hz) k u
      rw [Row.dsub] at hp
      refine hp.trans ?_
      have he₀ := d.close hy hz ha (Row.anti d.rev i) (i:=1+2*i)
        (by omega) ⟨i,by omega⟩ (fun u=>by rw [hj',he]) (d.base h hi) u
      refine (mul_le_mul_of_nonneg_right he₀ (pow_nonneg d.pos.le _)).trans ?_
      rw [←pow_add,←d.pow]
      exact pow_le_pow_of_le_one d.pos.le d.toScale.lt.le (by rw [pow_succ];dsimp [k];omega)
    have hbad := hClose.small.mp hsmall
    dsimp only [Z] at hbad
    rw [←diff_add] at hbad
    have hh := (h (k+i)).1 hbad
    dsimp [k] at hh
    omega
  rw [hj',he,hi']

theorem Pen.digits (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hy:Row ρ v Y) (ha:ReverseSign Y) (hb:Bdd Y)
    {c:ℕ} (hcut:Cut Y c (2^n)) {k:ℕ} (hk:c+k<2^n) (t:M (n+1)) :
    ‖iterGap k Y t‖=r^(1+2*(c+k)) := by
  refine d.exact_value h (hy.delta k) (Row.anti ha k) (hb.iterate_gap k) hk ?_ t
  intro j
  rw [←diff_add,hcut _]
  omega

#print axioms Pen.cost
#print axioms Pen.base
#print axioms Pen.exact_value
#print axioms Pen.digits
end DotsCurve.Center.Receiver.CM.AxisPair.Ray