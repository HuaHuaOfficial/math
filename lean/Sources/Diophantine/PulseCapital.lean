import DotsPulseMetric

/-! CP3444–3472. Uniform separation in a full integral signal lattice.
The loss is the exponent of its saturation quotient, never a multiple
of the reduction precision.  The actual test element may be changed by
an arbitrary precision-dependent multiple of 2^e. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCT.Pass
open Filter Module
open scoped Classical
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] [Module.Finite O V]

theorem stable (T:Submodule O V):
    ∃c:ℕ,∀e:ℕ,∀y:V,(2:O)^e • y∈T → (2:O)^c • y∈T:=by
  let f:Module.End O (V ⧸ T):=(2:O) • LinearMap.id
  obtain ⟨c,hc⟩:=(LinearMap.eventually_iSup_ker_pow_eq f).exists
  have h (e:ℕ) (y:V) : (2:O)^e • y∈T ↔ T.mkQ y∈LinearMap.ker (f^e):=by
    have he:(f^e) (T.mkQ y)=(2:O)^e • (T.mkQ y):=by
      induction e with
      | zero=>simp
      | succ e ih=>
        rw [pow_succ' f,pow_succ' (2:O),mul_smul]
        change (2:O) • ((f^e) (T.mkQ y))=_
        rw [ih]
    rw [LinearMap.mem_ker,he,←map_smul,←LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨c,fun e y hy=>(h c y).mpr ?_⟩
  rw [←hc]
  exact le_iSup (fun n:ℕ=>LinearMap.ker (f^n)) e ((h e y).mp hy)

theorem divide (T:Submodule O V) (c e:ℕ)
    (hc:∀e:ℕ,∀y:V,(2:O)^e • y∈T → (2:O)^c • y∈T)
    (x:T) (hd:(2:V)^(e+c)∣x.val):
    ∃y:T,x=(2:O)^e • y:=by
  obtain ⟨y,hy⟩:=hd
  have he:∀k:ℕ,(2:O)^k • y=(2:V)^k*y:=by
    intro k
    rw [Algebra.smul_def,map_pow,map_ofNat]
  have ht:(2:O)^(e+c) • y∈T:=by rw [he,←hy]; exact x.property
  refine ⟨⟨_,hc (e+c) y ht⟩,Subtype.ext ?_⟩
  change x.val=(2:O)^e • ((2:O)^c • y)
  rw [←mul_smul,←pow_add,he,hy]

theorem distinguish (T:Submodule O V) (e:ℕ)
    {I:Type} [Fintype I] (b:Module.Basis I O T) :
    ∃a:(I→ZMod (2^e))→T,∀i j,(∃y:T,a i-a j=(2:O)^e • y)→i=j:=by
  let a (i:I→ZMod (2^e)):=b.equivFun.symm (fun t=>((i t).val:O))
  refine ⟨a,?_⟩
  rintro i j ⟨y,hy⟩
  funext t
  have h:=congrArg (fun x:T=>b.equivFun x t) hy
  have he:∀i:I→ZMod (2^e),b.equivFun (a i) t=((i t).val:O):=
    fun i=>congrFun (b.equivFun.apply_symm_apply _) t
  change b.equivFun (a i-a j) t=b.equivFun ((2:O)^e • y) t at h
  rw [map_sub,Pi.sub_apply,he,he,map_smul,Pi.smul_apply,smul_eq_mul] at h
  have hd:(2:O)^e∣((i t).val:O)-((j t).val:O):=⟨_,h⟩
  rw [←Ideal.mem_span_singleton,show (2:O)=((2:ℕ):O) by norm_num,
    ←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_natCast,map_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_eq_zero] at hd
  exact hd

variable [Module.Free O V]
def imageRank (z:V):ℕ:=finrank O (LinearMap.range (Algebra.lmul O V z))

theorem capacity (z:V):
    ∃c:ℕ,∀e:ℕ,∃U:Finset V,2^((e-c)*imageRank z)≤U.card ∧
      ∀x∈U,∀y∈U,∀w:V,(2:V)^e∣w-z→(2:V)^e∣(x-y)*w→x=y:=by
  let T:=LinearMap.range (Algebra.lmul O V z)
  obtain ⟨c,hc⟩:=stable T
  refine ⟨c,fun e=>?_⟩
  by_cases h: e<c
  · refine ⟨{0},by simp [Nat.sub_eq_zero_of_le h.le],?_⟩
    intro x hx y hy _ _ _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le' (le_of_not_gt h)
  let b:=Module.finBasis O T
  obtain ⟨a,ha⟩:=distinguish T k b
  have exists_x (j) : ∃x:V, z*x=(a j).val := (a j).property
  choose x hx using exists_x
  have sep (i j) (hd:(2:V)^(k+c)∣(x i-x j)*z):i=j:=by
    apply ha
    apply divide T c k hc
    change (2:V)^(k+c)∣(a i).val-(a j).val
    rw [←hx,←hx,←mul_sub]
    rwa [mul_comm z]
  have hi:Function.Injective x:=by
    intro i j hij
    apply sep i j
    rw [hij,sub_self,zero_mul]
    exact dvd_zero _
  refine ⟨Finset.univ.image x,?_,?_⟩
  · simpa only [Nat.add_sub_cancel,Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul,
      imageRank] using (le_refl (2^(k*finrank O T):ℕ))
  · intro u hu v hv w hw huv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
    apply congrArg x
    apply sep
    have hd:=dvd_sub huv (dvd_mul_of_dvd_right hw (x i-x j))
    rwa [mul_sub,sub_sub_cancel] at hd

#print axioms stable
#print axioms divide
#print axioms distinguish
#print axioms capacity
end DotsCT.Pass
end
