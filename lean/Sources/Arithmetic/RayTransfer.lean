import Mathlib

/-!
# Transfer for an index-two subgroup with a chosen involution
-/
noncomputable section
namespace AstraRay
open scoped Classical
variable {G B : Type*} [Group G] [CommGroup B] {H : Subgroup G} [H.Normal]
    {c : G} (hc : c ∉ H) (hc₂ : c^2=1) (h₂ : ∀ g : G, g ∉ H → c*g ∈ H)
    (χ : H →* B)

def adj (H : Subgroup G) [H.Normal] (u : G) : H →* H where
  toFun x := ⟨u*x.val*u⁻¹,(inferInstance : H.Normal).conj_mem x.val x.property u⟩
  map_one' := by apply Subtype.ext;simp
  map_mul' x y := by
    apply Subtype.ext
    change u*(x.val*y.val)*u⁻¹=u*x.val*u⁻¹*(u*y.val*u⁻¹)
    group

theorem adj_inv (x : H) (hu : c^2=1) : adj H c (adj H c x)=x := by
  apply Subtype.ext
  change c*(c*x.val*c⁻¹)*c⁻¹=x.val
  rw [show c⁻¹=c from inv_eq_of_mul_eq_one_right ((sq c).symm.trans hu)]
  have he := (sq c).symm.trans hu
  simp only [←mul_assoc,he,one_mul]
  rw [mul_assoc,he,mul_one]

def paired (c : G) (χ : H →* B) : H →* B := χ * χ.comp (adj H c)

theorem paired_adj (x : H) (hu : c^2=1) :
    paired c χ (adj H c x)=paired c χ x := by
  change χ _ * χ (adj H c (adj H c x))=χ x * χ (adj H c x)
  rw [adj_inv x hu,mul_comm]

omit [H.Normal] in
theorem outside_prod {x y : G} (hx : x∉H) (hy : y∈H) : x*y∉H := by
  intro h
  exact hx (by simpa using H.mul_mem h (H.inv_mem hy))

def foldTo (h₂ : ∀ g : G, g∉H → c*g∈H) (x : G) : H :=
  if hx : x∈H then ⟨x,hx⟩ else ⟨c*x,h₂ x hx⟩

omit [H.Normal] in
theorem fold_right {x y : G} (hy : y∈H) :
    foldTo h₂ (x*y)=foldTo h₂ x*⟨y,hy⟩ := by
  by_cases hx : x∈H
  · rw [foldTo,foldTo,dite_eq_left (H.mul_mem hx hy),dite_eq_left hx];rfl
  rw [foldTo,foldTo,dite_eq_right (outside_prod hx hy),dite_eq_right hx]
  exact Subtype.ext (mul_assoc c x y).symm

include hc hc₂ in
theorem fold_conj (x : G) : foldTo h₂ (x*c)=adj H c (foldTo h₂ x) := by
  have he : c*c=1 := (sq c).symm.trans hc₂
  have hi : c⁻¹=c := inv_eq_of_mul_eq_one_right he
  by_cases hx : x∈H
  · have hxc : x*c∉H := fun h => hc (by simpa using H.mul_mem (H.inv_mem hx) h)
    rw [foldTo,foldTo,dite_eq_right hxc,dite_eq_left hx]
    apply Subtype.ext
    change c*(x*c)=c*x*c⁻¹
    rw [hi,mul_assoc]
  have hn := (inferInstance : H.Normal).conj_mem _ (h₂ x hx) c
  rw [hi,←mul_assoc,he,one_mul] at hn
  rw [foldTo,foldTo,dite_eq_left hn,dite_eq_right hx]
  apply Subtype.ext
  change x*c=c*(c*x)*c⁻¹
  rw [hi,←mul_assoc,he,one_mul]

include hc hc₂ in
theorem fold_outer {x y : G} (hy : y∉H) :
    foldTo h₂ (x*y)=adj H c (foldTo h₂ x)*foldTo h₂ y := by
  have he : c*c=1 := (sq c).symm.trans hc₂
  have h : x*y=x*c*(c*y) := by rw [mul_assoc,←mul_assoc c,he,one_mul]
  have hy' : foldTo h₂ y=⟨c*y,h₂ y hy⟩ := by rw [foldTo,dite_eq_right hy]
  rw [h,fold_right h₂ (h₂ y hy),fold_conj hc hc₂ h₂,hy']

def transfer (hc : c∉H) (hc₂ : c^2=1) (h₂ : ∀ g : G, g∉H → c*g∈H)
    (χ : H →* B) : G →* B where
  toFun g := paired c χ (foldTo h₂ g)
  map_one' := by
    rw [foldTo,dite_eq_left H.one_mem]
    exact map_one (paired c χ)
  map_mul' x y := by
    by_cases hy : y∈H
    · have hy' : foldTo h₂ y=⟨y,hy⟩ := by rw [foldTo,dite_eq_left hy]
      rw [fold_right h₂ hy,hy',map_mul]
    rw [fold_outer hc hc₂ h₂ hy,map_mul,paired_adj χ _ hc₂]

theorem transfer_c : transfer hc hc₂ h₂ χ c=1 := by
  change paired c χ (foldTo h₂ c)=1
  rw [foldTo,dite_eq_right hc,show (⟨c*c,h₂ c hc⟩:H)=1 from Subtype.ext ((sq c).symm.trans hc₂),
    map_one]

theorem transfer_in {g : G} (hg : g∈H) :
    transfer hc hc₂ h₂ χ g=χ ⟨g,hg⟩*χ ⟨c*g*c⁻¹,(inferInstance : H.Normal).conj_mem g hg c⟩ := by
  change paired c χ (foldTo h₂ g)=_
  rw [foldTo,dite_eq_left hg]
  rfl

theorem transfer_any {g u : G} (hg : g∈H) (hu : u∉H) :
    transfer hc hc₂ h₂ χ g=χ ⟨g,hg⟩*χ ⟨u*g*u⁻¹,(inferInstance : H.Normal).conj_mem g hg u⟩ := by
  have hu' : u*c⁻¹ ∈ H := by
    have hn := (inferInstance : H.Normal).conj_mem _ (h₂ u hu) c
    rw [←mul_assoc,←sq,hc₂,one_mul] at hn
    exact hn
  let a : H := ⟨u*c⁻¹,hu'⟩
  let y : H := ⟨c*g*c⁻¹,(inferInstance : H.Normal).conj_mem g hg c⟩
  have he : (⟨u*g*u⁻¹,(inferInstance : H.Normal).conj_mem g hg u⟩:H)=a*y*a⁻¹ := by
    apply Subtype.ext
    change u*g*u⁻¹=u*c⁻¹*(c*g*c⁻¹)*(u*c⁻¹)⁻¹
    group
  rw [transfer_in hc hc₂ h₂ χ hg,he,map_mul,map_mul,map_inv,mul_comm (χ a),
    mul_assoc (χ y) (χ a),mul_inv_cancel,mul_one]

theorem transfer_out {g : G} (hg : g∉H) (hgg : g^2 ∈ H) :
    transfer hc hc₂ h₂ χ g=χ ⟨g^2,hgg⟩ := by
  change paired c χ (foldTo h₂ g)=_
  rw [foldTo,dite_eq_right hg]
  let x : H := ⟨c*g,h₂ g hg⟩
  change χ x*χ (adj H c x)=_
  rw [mul_comm,←map_mul]
  apply congrArg χ
  apply Subtype.ext
  change c*(c*g)*c⁻¹*(c*g)=g^2
  rw [←mul_assoc c c g,←sq,hc₂,one_mul,mul_assoc,inv_mul_cancel_left,sq]


theorem transfer_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [IsTopologicalGroup B]
    (ho : IsOpen (H:Set G)) (hχ : Continuous χ) :
    Continuous (transfer hc hc₂ h₂ χ) := by
  have hadj : Continuous (adj H c) := by
    apply Continuous.subtype_mk
    fun_prop
  have hp : Continuous (paired c χ) := hχ.mul (hχ.comp hadj)
  apply continuous_of_continuousAt_one (transfer hc hc₂ h₂ χ)
  have hf : ContinuousAt (foldTo h₂) 1 := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply continuousAt_id.congr
    filter_upwards [ho.mem_nhds H.one_mem] with g hg
    simp [foldTo,show g∈H from hg]
  exact hp.continuousAt.comp hf

end AstraRay
#print axioms AstraRay.transfer_any
#print axioms AstraRay.transfer_out
#print axioms AstraRay.transfer_continuous
