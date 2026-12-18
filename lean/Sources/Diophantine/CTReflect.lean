import DotsCTPrint
import DotsCTPivot
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Passing through the increasing tame periods

For any ultrafilter and escaping heights the period differences tend
to zero. A multiple with arbitrary *integral* coefficients still vanishes.
No cancellation of a denominator growing with the height is implicit.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace DotsCT.Ink
open PowerSeries DotsCurve.Horizontal Filter PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology
local notation "O" => ℤ_[2]
abbrev Tape := PowerSeries O

variable {ι:Type} {F:Filter ι} {V:Ultrafilter ι} {n:ι→ℕ}

theorem tape_limit (V:Ultrafilter ι) (x:ι→Tape) :
    ∃X:Tape, Tendsto x V (𝓝 X) := by
  let : CompactSpace Tape := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → O))
  exact ⟨(V.map x).lim,(V.map x).le_nhds_lim⟩

theorem sheet_limit (V:Ultrafilter ι) (x:ι→Sheet O) :
    ∃X:Sheet O, Tendsto x V (𝓝 X) := by
  let : CompactSpace (Sheet O) :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → (Unit →₀ ℕ) → O))
  exact ⟨(V.map x).lim,(V.map x).le_nhds_lim⟩

theorem wrap_limit (hn:Tendsto n F atTop) :
    Tendsto (fun i=>(wrap (n i):Tape)) F (𝓝 0) := by
  have h:Tendsto (fun i=>((2^n i : ℕ):O)) F (𝓝 0) := by
    apply Turn.padic
    intro j
    filter_upwards [hn.eventually (eventually_ge_atTop j)] with i hi
    rw [map_zero,map_natCast,CharP.cast_eq_zero_iff _ (2^j)]
    exact pow_dvd_pow _ hi
  simpa only [wrap,sub_self] using (Turn.power h).sub (tendsto_const_nhds (x:=(1:Tape)))

variable {u v:ι→Tape} {f g:Tape}

theorem limit_eq (hn:Tendsto n V atTop)
    (hu:Tendsto u V (𝓝 f)) (hv:Tendsto v V (𝓝 g))
    (h:∀ᶠ i in V, wrap (n i) ∣ u i-v i) : f=g := by
  have ex (i:ι) : ∃b:Tape,wrap (n i) ∣ u i-v i → u i-v i=wrap (n i)*b := by
    by_cases e:wrap (n i) ∣ u i-v i
    · obtain ⟨b,hb⟩:=e
      exact ⟨b,fun _=>hb⟩
    exact ⟨0,fun t=>False.elim (e t)⟩
  choose b hb using ex
  obtain ⟨B,hB⟩:=tape_limit V b
  have ht:= (wrap_limit hn).mul hB
  rw [zero_mul] at ht
  have ht':Tendsto (fun i=>u i-v i) V (𝓝 0):=by
    apply ht.congr'
    filter_upwards [h] with i hi
    exact (hb i hi).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (hu.sub hv) ht')

theorem limit_product (hn:Tendsto n V atTop)
    {a b c:∀i,I (n i)→O}
    (hu:Tendsto (fun i=>stamp (a i)) V (𝓝 f))
    (hv:Tendsto (fun i=>stamp (b i)) V (𝓝 g))
    (h:∀ᶠ i in V,c i=pair (a i) (b i)) :
    Tendsto (fun i=>stamp (c i)) V (𝓝 (f*g)) := by
  obtain ⟨w,hw⟩:=tape_limit V (fun i=>stamp (c i))
  have he:w=f*g:=by
    apply limit_eq hn hw (hu.mul hv)
    filter_upwards [h] with i hi
    change wrap (n i) ∣ stamp (c i)-stamp (a i)*stamp (b i)
    rw [hi]
    exact stamp_mul _ _
  rwa [←he]

theorem limit_projection {m:ι→ℕ} (hn:Tendsto n V atTop)
    (p:∀i,I (m i)→+*I (n i)) (a:∀i,I (m i)→O)
    (hu:Tendsto (fun i=>stamp (a i)) V (𝓝 f)) :
    Tendsto (fun i=>stamp (fold (p i) (a i))) V (𝓝 f) := by
  obtain ⟨w,hw⟩:=tape_limit V (fun i=>stamp (fold (p i) (a i)))
  have he:f=w:=limit_eq hn hu hw (Eventually.of_forall (fun i=>stamped _ _))
  rwa [he]

end DotsCT.Ink
#print axioms DotsCT.Ink.tape_limit
#print axioms DotsCT.Ink.sheet_limit
#print axioms DotsCT.Ink.wrap_limit
#print axioms DotsCT.Ink.limit_eq
#print axioms DotsCT.Ink.limit_product
#print axioms DotsCT.Ink.limit_projection
end

/-!
# Reflection acts by an associated element at the characteristic-zero center

The reverse row is not relabeled as the forward row.  The two differ
by the involution U ↦ −U/(1+U); this preserves order in the tame DVR.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace DotsCT.Ink
open PowerSeries DotsCurve.Horizontal Filter Finset PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology
local notation "O" => ℤ_[2]

def knot : Tapeˣ := (isUnit_iff_constantCoeff.mpr
  (show IsUnit (constantCoeff (1+X:Tape)) by simp)).unit
def mirror : Tape := X*(-(↑(knot⁻¹):Tape))

theorem mirror_nil : constantCoeff mirror=0 := by simp [mirror]
theorem mirror_subst : HasSubst mirror := HasSubst.of_constantCoeff_zero' mirror_nil
def turn : Tape→ₐ[O]Tape := substAlgHom mirror_subst

theorem turn_X : turn X=mirror := substAlgHom_X mirror_subst

theorem turn_const (x:O) : turn (C x)=C x := turn.commutes x

theorem turn_unit : turn (1+X)=↑(knot⁻¹) := by
  rw [map_add,map_one,turn_X,mirror,mul_neg,←sub_eq_add_neg]
  have hv:(1+X:Tape)*(↑(knot⁻¹):Tape)=1:=Units.mul_inv knot
  rw [add_mul,one_mul] at hv
  exact sub_eq_iff_eq_add.mpr hv.symm

theorem turn_low (f:Tape) (n:ℕ) :
    coeff n (turn f)=∑i∈range (n+1),coeff i f*coeff n (mirror^i) := by
  have e : turn f = subst (R:=O) mirror f := congrFun (coe_substAlgHom mirror_subst) f
  rw [e,coeff_subst' mirror_subst]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change coeff i f*coeff n (mirror^i)≠0 at hi
  by_contra hx
  have hn : n < i := lt_of_not_ge fun hh => hx (show i ∈ range (n+1) from
    Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
  have hd:(X:Tape)^i∣mirror^i:=pow_dvd_pow_of_dvd (dvd_mul_right _ _) i
  exact hi (by rw [X_pow_dvd_iff.mp hd n hn,mul_zero])

theorem turn_head (f:Tape) : constantCoeff (turn f)=constantCoeff f := by
  rw [←coeff_zero_eq_constantCoeff_apply,turn_low]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem turn_continuous : Continuous turn := by
  apply continuous_iff_continuousAt.mpr
  intro f
  rw [ContinuousAt,tendsto_iff_coeff_tendsto]
  intro n
  simp only [turn_low]
  apply tendsto_finsetSum
  intro i hi
  exact ((continuous_coeff O i).tendsto f).mul tendsto_const_nhds

theorem turn_table {h:ℕ} (f:I h→O) :
    wrap h ∣ stamp (fun i=>f (-i))-turn (stamp f) := by
  let A:=reduce O h
  let y:=A (1+X)
  let w:=A (↑(knot⁻¹))
  have hy:y^(2^h:ℕ)=1:=repeat_power h
  have hw:y*w=1:=by
    change A (knot:Tape)*A (↑(knot⁻¹))=1
    rw [←map_mul,Units.mul_inv,map_one]
  have back (i:I h) : y^(-i).val=w^i.val := by
    calc
      _ = y^(-i).val*(y^i.val*w^i.val) := by rw [←mul_pow,hw,one_pow,mul_one]
      _ = w^i.val := by
        rw [←mul_assoc,←power_add hy,neg_add_cancel,ZMod.val_zero,pow_zero,one_mul]
  rw [←reduce_iff]
  unfold stamp
  conv_lhs=>rw [←Equiv.sum_comp (Equiv.neg (I h))]
  simp only [map_sum,map_mul,map_pow,turn_const,turn_unit,Equiv.neg_apply,neg_neg]
  refine sum_congr rfl fun i _=>?_
  exact congrArg (fun z=>A (C (f i))*z) (back i)

theorem turn_limit {ι:Type} {V:Ultrafilter ι} {n:ι→ℕ}
    (hn:Tendsto n V atTop) {a:∀i,I (n i)→O} {f:Tape}
    (ha:Tendsto (fun i=>stamp (a i)) V (𝓝 f)) :
    Tendsto (fun i=>stamp (fun j=>a i (-j))) V (𝓝 (turn f)) := by
  obtain ⟨r,hr⟩:=tape_limit V (fun i=>stamp (fun j=>a i (-j)))
  have he:r=turn f:=limit_eq hn hr ((turn_continuous.tendsto f).comp ha)
    (Eventually.of_forall (fun i=>turn_table (a i)))
  rwa [←he]

theorem turn_associated {R:Type} [CommRing R] (σ:Tape→+*R)
    (hs:∀x:Tape,constantCoeff x≠0→IsUnit (σ x)) (f:Tape) :
    ∃u:R,IsUnit u ∧ σ (turn f)=u*σ f := by
  by_cases hf:f=0
  · exact ⟨1,isUnit_one,by simp [hf]⟩
  let d:=f.order.toNat
  let A:=f.divXPowOrder
  have he:(X:Tape)^d*A=f:=X_pow_order_mul_divXPowOrder
  have hA:constantCoeff A≠0:=constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hf
  obtain ⟨v,hv⟩:=hs A hA
  let b:Tape:= -(↑(knot⁻¹):Tape)
  have hb:IsUnit (σ b):=by
    unfold b
    exact ((knot⁻¹).isUnit.neg).map σ
  have ha:IsUnit (σ (turn A)):=hs _ (by rw [turn_head];exact hA)
  refine ⟨σ b^d * σ (turn A)* ↑(v⁻¹), ((hb.pow d).mul ha).mul (v⁻¹).isUnit,?_⟩
  rw [←he,map_mul turn,map_pow turn,turn_X]
  change σ ((X*b)^d*turn A)=_*σ (X^d*A)
  rw [map_mul σ,map_mul σ (X^d),map_pow σ,map_pow σ,map_mul σ X b,mul_pow,←hv]
  calc
    _ = (σ b ^ d * σ (turn A)) * σ X ^ d * (↑(v⁻¹)*v:R) := by rw [Units.inv_mul,mul_one];ring
    _ = _ := by ring

end DotsCT.Ink
#print axioms DotsCT.Ink.turn_unit
#print axioms DotsCT.Ink.turn_continuous
#print axioms DotsCT.Ink.turn_table
#print axioms DotsCT.Ink.turn_limit
#print axioms DotsCT.Ink.turn_associated
end