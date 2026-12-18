import ReceiverCMHead
import ReceiverCMShadow
import DotsKummerChart
import Mathlib.Data.Nat.ChineseRemainder

/-! CP329. The twist of the bottom by one half of a primitive period.
For an even level, the source L of the marked arrow L ⊂ H stays fixed
under the last dyadic flip. In the dual orientation H=⟨y,w⟩, L=⟨Ny,w⟩,
requiring w∈2 ker π is important when 2 exactly divides the level. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {π : A →+* ZMod N} {I : Ideal A}

def Runs (H : AddSubgroup A) (y w : A) : Prop :=
  ∀ x : A, x ∈ H ↔ ∃ i j : ℤ, x=(i:A)*y+(j:A)*w

theorem Runs.first {H : AddSubgroup A} {y w : A} (h : Runs H y w) : y∈H :=
  (h y).2 ⟨1,0,by simp⟩

theorem Runs.second {H : AddSubgroup A} {y w : A} (h : Runs H y w) : w∈H :=
  (h w).2 ⟨0,1,by simp⟩

theorem Runs.mk {H : AddSubgroup A} {y w : A} (hy : y∈H) (hw : w∈H)
    (h : ∀x∈H, ∃ i j : ℤ, x=(i:A)*y+(j:A)*w) : Runs H y w := by
  refine fun x => ⟨h x,?_⟩
  rintro ⟨i,j,rfl⟩
  rw [← zsmul_eq_mul,← zsmul_eq_mul]
  exact H.add_mem (H.zsmul_mem hy _) (H.zsmul_mem hw _)

theorem Runs.shear {H : AddSubgroup A} {y w : A} (h : Runs H y w) (c : ℤ) :
    Runs H y (w+(c:A)*y) := by
  refine Runs.mk h.first ((h _).2 ⟨c,1,by simp [add_comm]⟩) ?_
  intro x hx
  obtain ⟨i,j,rfl⟩ := (h _).1 hx
  exact ⟨i-j*c,j,by push_cast;ring⟩

private theorem two_unique {b : ℕ} [NeZero b] {x y : ZMod b} (hx : x≠0) (hy : y≠0)
    (he : 2*x=0) (hf : 2*y=0) : x=y := by
  have hv {z : ZMod b} (h : z≠0) (ht : 2*z=0) : 2*z.val=b := by
    rw [two_mul,←neg_eq_iff_add_eq_zero,ZMod.neg_eq_self_iff] at ht
    exact ht.resolve_left h
  have hval : x.val=y.val := Nat.eq_of_mul_eq_mul_left zero_lt_two
    ((hv hx he).trans (hv hy hf).symm)
  rw [← ZMod.natCast_zmod_val x,hval,ZMod.natCast_zmod_val]

private theorem flip_double (u : U n) :
    2*((flip n*u).val)=2*u.val := by
  have hh : 2*(flip n).val=2 := by
    change 2*red (n+2) (1+2^(n+1))=2
    have h : red (n+2) (2*(1+2^(n+1)))=red (n+2) 2 := by
      rw [← sub_eq_zero,← map_sub,red_zero]
      exact ⟨1,by ring⟩
    simpa only [map_mul,map_ofNat] using h
  rw [Units.val_mul,←mul_assoc,hh]

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [NeZero N]
    {S : DyadicAt p π} (D : Fibre S.e o (n+1))

theorem common_source (hd : 2∣N) (hi : Clean I 2) (u : U (n+1)) :
    level π (D.orbit I (flip (n+1)*u)) = level π (D.orbit I u) := by
  obtain ⟨Q,hQ⟩ := hd
  have hN : N=2^1*Q := by simpa using hQ
  have hu (v : U (n+1)) :
      level π (D.orbit I v) = scale ((2:A)^1) (level (Head.part π (Head.div_right hN))
        (descendant o S.e I v (n+1+1))) := by
    rw [←descendant_top o S.e I D v]
    exact Head.factor o S hN ⟨Q,hQ⟩ hi (Tate.lift v).isUnit (n+1+1)
  rw [hu,hu u,projected o S.e I u le_rfl]

theorem twin_basis (hd : 2∣N) (hi : Clean I 2) (u : U (n+1))
    {y v : A} (hy : IsUnit (π y))
    (hH : Runs (D.orbit I u) y (2*v))
    (hL : Runs (level π (D.orbit I u)) ((N:A)*y) (2*v))
    (hv : π v=0) (hout : v∉D.orbit I u) :
    Runs (D.orbit I (flip (n+1)*u)) (y+v) (2*v) ∧
    Runs (level π (D.orbit I (flip (n+1)*u))) ((N:A)*(y+v)) (2*v) := by
  let t : U (n+1) := flip (n+1)*u
  have he : level π (D.orbit I t) = level π (D.orbit I u) := common_source D hd hi u
  obtain ⟨g,hg⟩ := hd
  have hg' : (N:A) = 2*(g:A) := by rw [hg,Nat.cast_mul,Nat.cast_ofNat]
  have hL' : Runs (level π (D.orbit I t)) ((N:A)*(y+v)) (2*v) := by
    rw [he,show (N:A)*(y+v)=(N:A)*y+((g:ℤ):A)*(2*v) by rw [hg'];push_cast;ring]
    refine Runs.mk ((hL _).2 ⟨1,g,by simp⟩) hL.second ?_
    intro x hx
    obtain ⟨i,j,rfl⟩ := (hL _).1 hx
    exact ⟨i,j-i*g,by push_cast;ring⟩
  have hw : 2*v ∈ D.orbit I t := hL'.second.1
  have hva : v∈I := by
    obtain ⟨a,ha,b,hb,hab⟩ := hi.exists
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hb
    have hh := I.add_mem (I.mul_mem_left v ha)
      (I.mul_mem_left z ((D.mem_left _ _).mp hw).1)
    rw [show v*a+z*(2*v)=v by rw [Nat.cast_ofNat] at hz;rw [hz] at hab;linear_combination v*hab] at hh
    exact hh
  have hvi : v∉D.orbit I t := by
    intro hv'
    have hv'' : v∈level π (D.orbit I t) := ⟨hv',hv⟩
    rw [he] at hv''
    exact hout hv''.1
  have hyi : y∉D.orbit I t := by
    intro hy'
    obtain ⟨a,ha,ha₁,ha₂⟩ := D.axis hi u
    have h' : a ∈ D.orbit I t := by
      obtain ⟨i,j,rfl⟩ := (hH _).1 ha
      rw [← zsmul_eq_mul,← zsmul_eq_mul]
      exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hy' _) (AddSubgroup.zsmul_mem _ hw _)
    have heq : u=t := Units.ext (by simpa [ha₁,ha₂] using ((D.mem_left _ _).mp h').2)
    have ht : flip (n+1)=1 := mul_right_cancel (heq.symm.trans (one_mul u).symm)
    exact flip_digit (Nat.succ_pos n) ((digit_kernel _ _).2 (.inl ht))
  let χ (x : A) := D.l x - t.val*D.r x
  have hχ (x : A) (hi' : x∈I) : χ x=0 ↔ x∈D.orbit I t := by
    exact ⟨fun h => (D.mem_left _ _).2 ⟨hi',sub_eq_zero.mp h⟩,
      fun h => sub_eq_zero.mpr ((D.mem_left _ _).1 h).2⟩
  have hya := (D.mem_left _ _).mp hH.first
  have hty : 2*χ y=0 := by
    unfold χ
    rw [hya.2,mul_sub,← mul_assoc,←mul_assoc]
    exact sub_eq_zero.mpr (congrArg (fun a => a*D.r y) (flip_double u).symm)
  have htv : 2*χ v=0 := by
    unfold χ
    have h := ((D.mem_left _ _).mp hw).2
    rw [map_mul,map_mul,map_ofNat,map_ofNat] at h
    linear_combination h
  have hχ' : χ y=χ v := two_unique (mt (hχ y hya.1).mp hyi) (mt (hχ v hva).mp hvi) hty htv
  have hvy : y+v ∈ D.orbit I t := by
    rw [←hχ _ (I.add_mem hya.1 hva),show χ (y+v)=χ y+χ v by unfold χ;rw [map_add,map_add];ring,
      hχ',←two_mul,htv]
  refine ⟨Runs.mk hvy hw ?_,hL'⟩
  intro x hx
  obtain ⟨z,hz⟩ : ∃z:ℤ, (z:ZMod N)*π y=π x := by
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective (π x * hy.unit.inv)
    exact ⟨z,by rw [hz,mul_assoc,show hy.unit.inv*π y=1 from Units.inv_mul hy.unit,mul_one]⟩
  have hh : x-(z:A)*(y+v)∈level π (D.orbit I t) := by
    refine ⟨AddSubgroup.sub_mem _ hx (by rw [← zsmul_eq_mul];exact AddSubgroup.zsmul_mem _ hvy _),?_⟩
    change π (x-(z:A)*(y+v))=0
    rw [map_sub,map_mul,map_intCast,map_add,hv,add_zero,hz,sub_self]
  obtain ⟨i,j,hij⟩ := (hL' _).1 hh
  exact ⟨i*N+z,j,by push_cast;linear_combination hij⟩

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.common_source
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.twin_basis
end

/-! CP330. Simultaneous adapted periods for the last dyadic shift and
all V_r. A single integral shear works for a fixed point and every
prime of its level, including prime powers in that level. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate
open scoped Classical nonZeroDivisors
variable {A : Type} [CommRing A] {N r Q : ℕ} [NeZero N]
    {π : A →+* ZMod N} {I : Ideal A} {w y : A}

private theorem lift_digit (hn : N=r*Q) (hr : 0<r)
    (z : ZMod N) (hz : (r:ZMod N)*z=0) :
    ∃a:ℕ, z=(Q:ZMod N)*a := by
  have h : N ∣ r*z.val := (CharP.cast_eq_zero_iff (ZMod N) N _).mp (by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,hz])
  have hh := dvd_trans (dvd_of_eq hn.symm) h
  obtain ⟨a,ha⟩ := (Nat.mul_dvd_mul_iff_left hr).1 hh
  exact ⟨a,by rw [←Nat.cast_mul,←ha,ZMod.natCast_zmod_val]⟩

private theorem adjust (hn : N=r*Q) (hr : 0<r) (x : A)
    (hx : (r:ZMod N)*π x=0) (hu : IsUnit (Head.part π (Head.div_left hn) y)) :
    ∃c:ℕ, ∀k:ℕ, k ≡ c [MOD r] → π (x+(Q:A)*k*y)=0 := by
  let ϕ := ZMod.castHom (Head.div_left hn) (ZMod r)
  obtain ⟨a,ha⟩ := lift_digit hn hr (π x) hx
  have hv : IsUnit (ϕ (π y)) := hu
  let _ : NeZero r := ⟨hr.ne'⟩
  let c := -(a:ZMod r) * hv.unit.inv
  refine ⟨c.val,?_⟩
  intro k hk
  have he : (k:ZMod r)=c := (ZMod.natCast_eq_natCast_iff _ _ r).2 hk |>.trans
    (ZMod.natCast_zmod_val _)
  have h₀ : π ((Q:A)*((a:A)+(k:A)*y))=0 := by
    rw [Head.divide π hn (Head.div_left hn)]
    change ϕ (π ((a:A)+(k:A)*y)) = 0
    simp only [map_add,map_mul,map_natCast,he]
    change (a:ZMod r)+ ((-(a:ZMod r))* hv.unit.inv) * ϕ (π y)=0
    rw [mul_assoc,show hv.unit.inv*ϕ (π y)=1 from Units.inv_mul hv.unit,mul_one,add_neg_cancel]
  rw [map_mul,map_add,map_mul,map_natCast,map_natCast,map_natCast] at h₀
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast,ha]
  linear_combination h₀

private theorem odd_shear (hi : Clean I N) (hy : y∈I) (hu : IsUnit (π y))
    (hw : w∈I) (h₀ : π w=0) (hr : r∣N) (hpos : 0<r)
    (P : Split A r) (hp : P.l=Head.part π hr) :
    ∃c : ℕ, ∀k:ℕ, k ≡ c [MOD r] →
      w+(N:A)*k*y ∈ RingHom.ker P.l * (I*RingHom.ker π) := by
  obtain ⟨Q,hn⟩ := show r∣N from hr
  obtain ⟨z,hz,hz'⟩ := P.onto 1 0
  have hz₁ : P.l w=0 := by rw [hp,Head.part,RingHom.comp_apply,h₀,map_zero]
  let g : I := ⟨z*w,I.mul_mem_left _ hw⟩
  obtain ⟨u,hu'⟩ := P.pair_ker (hi.smaller (Head.div_left hn)) g
    (by change P.l (z*w)=0;rw [map_mul,hz₁,mul_zero])
    (by change P.r (z*w)=0;rw [map_mul,hz',zero_mul])
  have hu₁ : (r:A)*(u:A)=z*w := by
    simpa [g,nsmul_eq_mul] using congrArg (fun t:I => (t:A)) hu'
  have h₁ : (r:ZMod N)*π u=0 := by
    rw [←map_natCast π,←map_mul,hu₁,map_mul,h₀,mul_zero]
  have hzy : IsUnit (Head.part π (Head.div_left hn) (z*y)) := by
    rw [← hp,map_mul,hz,one_mul,hp]
    exact hu.map (ZMod.castHom (Head.div_left hn) (ZMod r))
  obtain ⟨c,hc⟩ := adjust hn hpos (u:A) h₁ hzy
  refine ⟨c,fun k hk => ?_⟩
  rw [hi.ker_inf]
  let a := (u:A)+(Q:A)*k*(z*y)
  have ha : a∈(I ⊓ RingHom.ker π : Ideal A) :=
    ⟨I.add_mem u.property (I.mul_mem_left _ (I.mul_mem_left z hy)),hc k hk⟩
  have hb : w+(N:A)*k*y ∈ (I ⊓ RingHom.ker π : Ideal A) := by
    refine ⟨I.add_mem hw (I.mul_mem_left _ hy),?_⟩
    change π (w+(N:A)*k*y)=0
    simp [h₀]
  have hza : z*(w+(N:A)*k*y)=(r:A)*a := by
    unfold a
    have hn' : (N:A)=(r:A)*Q := by rw [hn,Nat.cast_mul]
    rw [hn']
    linear_combination -hu₁
  have h₃ : (r:A) ∈ RingHom.ker P.l := by simp
  have h₄ : 1-z ∈ RingHom.ker P.l := by simp [hz]
  have h₅ := Ideal.mul_mem_mul h₃ ha
  rw [← hza] at h₅
  convert (RingHom.ker P.l * (I ⊓ RingHom.ker π)).add_mem h₅ (Ideal.mul_mem_mul h₄ hb)
    using 1
  ring

def Fans (π : A →+* ZMod N) : Prop :=
  ∀r∈tame N, ∃ (hd : r ∣ N) (P : Split A r), P.l=Head.part π hd

def Flush (π : A →+* ZMod N) (I : Ideal A) (w : A) : Prop :=
  ∀r∈tame N, ∀hr:r∣N, w∈RingHom.ker (Head.part π hr) * (I*RingHom.ker π)

/-- Choose one shear for the whole level, without replacing the
original ideal by a potentially non-coprime translated ideal. -/
theorem all_shear (hi : Clean I N) (hy : y∈I) (hu : IsUnit (π y))
    (hw : w∈I) (h₀ : π w=0) (hd : 2∣N) (hx : ∃v:A, 2*v=w)
    (hP : Fans π) :
    ∃ (k:ℕ) (v:A), w+(N:A)*k*y=2*v ∧ π v=0 ∧ Flush π I (2*v) := by
  have hp : ∀r∈tame N, ∃c:ℕ, ∀k:ℕ, k ≡ c [MOD r] →
      ∀hr:r∣N,w+(N:A)*k*y∈RingHom.ker (Head.part π hr) * (I*RingHom.ker π) := by
    intro r hr
    obtain ⟨h,P,hP⟩ := hP r hr
    obtain ⟨c,hc⟩ := odd_shear hi hy hu hw h₀ h
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2).1.pos P hP
    rw [hP] at hc
    exact ⟨c,fun k hk _ => hc k hk⟩
  choose! c hc using hp
  obtain ⟨z,hz⟩ := hx
  obtain ⟨Q,hQ⟩ := hd
  have hz' : ((2:ℕ):ZMod N)*π z=0 := by
    rw [←map_natCast π,←map_mul,Nat.cast_ofNat,hz,h₀]
  obtain ⟨c₂,hc₂⟩ := adjust hQ zero_lt_two z hz'
    (y:=y) (hu.map (ZMod.castHom (Head.div_left hQ) (ZMod 2)))
  let b := fun r => if r=2 then c₂ else c r
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset b id N.primeFactors
    (fun _ hr => (Nat.mem_primeFactors.mp hr).1.ne_zero)
    (fun _ hr _ hs hrs => (Nat.coprime_primes (Nat.mem_primeFactors.mp hr).1
      (Nat.mem_primeFactors.mp hs).1).mpr hrs)
  let v := z+(Q:A)*k*y
  have hv : w+(N:A)*k*y=2*v := by
    unfold v
    rw [←hz,hQ,Nat.cast_mul,Nat.cast_ofNat];ring
  refine ⟨k,v,hv,hc₂ k ?_,?_⟩
  · simpa [b] using hk 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,⟨Q,hQ⟩,NeZero.ne N⟩)
  rw [← hv]
  intro r hr
  obtain ⟨hr₂,hr'⟩ := Finset.mem_erase.mp hr
  exact hc r hr k (by simpa [b,hr₂] using hk r hr')

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.all_shear
end