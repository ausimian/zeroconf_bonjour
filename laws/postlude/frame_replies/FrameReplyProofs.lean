module

public import Lynx
public import Elixir.Zeroconf.Bonjour.Wire.Header
public import Elixir.Zeroconf.Bonjour.Wire.Frame
public import Elixir.Zeroconf.Bonjour.WireLawsTest

@[expose] public section

namespace FrameReplyProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem binarySegment_all_bin (bs : List UInt8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩

private theorem binarySegment_exact8 (ctx : List UInt8) (hctx : ctx.length = 8) :
    Lynx.Term.Bitstring.binarySegment (bin ctx) (.integer 8) 8 = .ok (bin ctx) := by
  have hctx_sz : (ByteArray.mk ctx.toArray).size = 8 := by simp [ByteArray.size, hctx]
  have hbits : 8 * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨ctx.toArray⟩ 0 := by
    simp [Lynx.Term.Bitstring.bitSize, hctx_sz]
  have hlen : (Lynx.Term.Bitstring.toBits ⟨ctx.toArray⟩ 0).length = 64 := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned, hctx_sz]
  simp [bin, Lynx.Term.Bitstring.binarySegment, hbits,
    List.take_of_length_le (show (Lynx.Term.Bitstring.toBits ⟨ctx.toArray⟩ 0).length ≤ 64 by omega),
    Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem append_bin (a b : List UInt8) :
    Lynx.Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, Lynx.Term.Bitstring.append_bytes]

private def u32BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private def u16BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private def s32ToU32 (z : Int) : Nat :=
  if 0 ≤ z then z.toNat else (z + 2 ^ 32).toNat

private theorem ui8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u32BeBytes_foldl (n : Nat) (hn : n < 2 ^ 32) :
    (u32BeBytes n).foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u32BeBytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem u16BeBytes_foldl (n : Nat) (hn : n < 2 ^ 16) :
    (u16BeBytes n).foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u16BeBytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem mod256_div_pow_mod2 (m k : Nat) (hk : k < 8) :
    (m % 256) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
  have h256 : 256 = 2 ^ (8 - k) * 2 ^ k := by
    have hsum : 8 - k + k = 8 := by omega
    rw [← Nat.pow_add, hsum]
  have hdvd : 2 ∣ 2 ^ (8 - k) := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 8 - k by omega)
  rw [h256, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ hdvd]

private theorem ui8_msb_eq (x j : Nat) (hx : x < 256) (hj : j < 8) :
    (UInt8.ofNat x).toBitVec.getMsbD j = decide ((x / 2 ^ (7 - j)) % 2 = 1) := by
  simp only [BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - j = 7 - j by omega,
    hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hval : (UInt8.ofNat x).toBitVec.toNat = x := ui8_ofNat_toNat x hx
  rw [hval]

private theorem integerBits_big_32_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u32BeBytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
  · intro i h1 _
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u32BeBytes n).toArray).size := by change i / 8 < 4; omega
    rw [getElem!_pos _ (i / 8) hidx, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (32 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (31 - i)) % 2 = 1) := by
      rw [show 32 - 1 - i = 31 - i by omega, Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (31 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq | hq | hq
    · have hpow : 31 - i = 24 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (16777216 : Nat) = 2 ^ 24 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 16 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 8 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 7 - i % 8 := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk, hpow]

private theorem integerBits_big_16_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u16BeBytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
  · intro i h1 _
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u16BeBytes n).toArray).size := by change i / 8 < 2; omega
    rw [getElem!_pos _ (i / 8) hidx, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (16 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (15 - i)) % 2 = 1) := by
      rw [show 16 - 1 - i = 15 - i by omega, Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (15 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq
    · have hpow : 15 - i = 8 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u16BeBytes, List.getElem_toArray, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 15 - i = 7 - i % 8 := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u16BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk, hpow]

private theorem integerSegment_u32_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false)) = _
  rw [integerBits_big_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem integerSegment_u16_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 16) 1 Bool.false =
      .ok (bin (u16BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false)) = _
  rw [integerBits_big_16_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem int_shift_add_pow32 (z : Int) (k : Nat) (hk : k < 32) :
    (z + (2 : Int) ^ 32) >>> k % 2 = z >>> k % 2 := by
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  have hpow_nat : (2 : Nat) ^ 32 = 2 ^ (32 - k) * 2 ^ k := by
    have hsum : 32 - k + k = 32 := by omega
    rw [← Nat.pow_add, hsum]
  have hpow : (2 : Int) ^ 32 = ((2 : Nat) ^ (32 - k) : Int) * ((2 : Nat) ^ k : Int) := by
    exact_mod_cast hpow_nat
  have hpos : ((2 : Nat) ^ k : Int) ≠ 0 := by
    have hgt : 0 < (2 : Nat) ^ k := Nat.pow_pos (by decide)
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgt)
  have hediv : (z + (2 : Int) ^ 32) / ((2 : Nat) ^ k : Int) =
      z / ((2 : Nat) ^ k : Int) + ((2 : Nat) ^ (32 - k) : Int) := by
    rw [hpow, Int.add_mul_ediv_right _ _ hpos]
  have hdvd2 : (2 : Int) ∣ ((2 : Nat) ^ (32 - k) : Int) :=
    Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 32 - k by omega))
  change (z + (2 : Int) ^ 32) / ((2 : Nat) ^ k : Int) % 2 = z / ((2 : Nat) ^ k : Int) % 2
  rw [hediv]
  obtain ⟨q, hq⟩ := hdvd2
  rw [hq]; omega

private theorem integerSegment_s32_big (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    Lynx.Term.Bitstring.integerSegment (.integer z) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes (s32ToU32 z))) := by
  have hbits_eq :
      Lynx.Term.Bitstring.integerBits z 32 Bool.false =
        Lynx.Term.Bitstring.integerBits ((s32ToU32 z : Nat) : Int) 32 Bool.false := by
    apply List.ext_getElem
    · simp [Lynx.Term.Bitstring.integerBits_length]
    · intro i h1 _
      simp only [Lynx.Term.Bitstring.integerBits_length] at h1
      simp only [Lynx.Term.Bitstring.integerBits, List.getElem_map, List.getElem_range,
        Bool.false_eq_true, ↓reduceIte]
      have heq_shift : z >>> (32 - 1 - i) % 2 = ((s32ToU32 z : Nat) : Int) >>> (32 - 1 - i) % 2 := by
        by_cases h0 : 0 ≤ z
        · have hz : ((s32ToU32 z : Nat) : Int) = z := by simp [s32ToU32, h0]; omega
          rw [hz]
        · have hz : ((s32ToU32 z : Nat) : Int) = z + (2 : Int) ^ 32 := by simp [s32ToU32, h0]; omega
          rw [hz, int_shift_add_pow32 z (32 - 1 - i) (by omega)]
      simp [heq_shift]
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits z 32 Bool.false)) = _
  rw [hbits_eq, integerBits_big_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem matchInteger_s32_big (z : Int) (tail : List UInt8)
    (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes (s32ToU32 z) ++ tail)) (.integer 32) 1
      Bool.true Bool.false = some (.integer z, bin tail) := by
  have hu_lt : s32ToU32 z < 2 ^ 32 := by simp [s32ToU32]; split <;> omega
  have h1 := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes (s32ToU32 z)) tail
    (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
  rw [u32BeBytes_foldl (s32ToU32 z) hu_lt] at h1
  simp only [bin, Lynx.Term.Bitstring.matchInteger] at h1 ⊢
  have hbits : 32 ≤ (Lynx.Term.Bitstring.toBits ⟨(u32BeBytes (s32ToU32 z) ++ tail).toArray⟩ 0).length := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned]; simp [ByteArray.size, u32BeBytes]; omega
  have h32 : Int.toNat 32 = 32 := rfl
  simp only [show (0 : Int) ≤ 32 by decide, show (1 : Nat) ≤ 1 by decide,
    show (1 : Nat) ≤ 256 by decide, h32, Nat.mul_one, hbits, and_self, ↓reduceIte] at h1 ⊢
  have hdec : Lynx.Term.Bitstring.decodeInteger
      ((Lynx.Term.Bitstring.toBits ⟨(u32BeBytes (s32ToU32 z) ++ tail).toArray⟩ 0).take 32) Bool.false =
      s32ToU32 z := by
    have hpair := Option.some.inj h1
    have hfst := (Prod.mk.inj hpair).1
    exact Int.ofNat.inj (Lynx.Term.integer.inj hfst)
  have hdrop : Lynx.Term.Bitstring.ofBits
      ((Lynx.Term.Bitstring.toBits ⟨(u32BeBytes (s32ToU32 z) ++ tail).toArray⟩ 0).drop 32) =
      bin tail :=
    (Prod.mk.inj (Option.some.inj h1)).2
  rw [hdec, hdrop]
  by_cases h0 : 0 ≤ z
  · have hge : ¬ (s32ToU32 z ≥ 2 ^ 31) := by simp [s32ToU32, h0]; omega
    have hz : ((s32ToU32 z : Nat) : Int) = z := by simp [s32ToU32, h0]; omega
    simp [hge, hz, bin]
  · have hge : s32ToU32 z ≥ 2 ^ 31 := by simp [s32ToU32, h0]; omega
    have hz : ((s32ToU32 z : Nat) : Int) - 4294967296 = z := by simp [s32ToU32, h0]; omega
    simp [hge, hz, bin]

private theorem matchBinary_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    Lynx.Term.Bitstring.matchBinary (bin bs) (.integer n) 8 =
      some (bin (bs.take n), bin (bs.drop n)) := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hbits : n * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
    simp only [Lynx.Term.Bitstring.bitSize, hsz]
    by_cases h0 : bs.length = 0
    · omega
    · simp [h0]; omega
  simp [bin, Lynx.Term.Bitstring.matchBinary, hbits, show n * 8 / 8 = n by omega]

private theorem matchTail_aligned (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchInteger_byte_bin (b : UInt8) (bs : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bin (b :: bs)) (.integer 8) 1 Bool.false Bool.false =
      some (.integer b.toNat, bin bs) :=
  Lynx.Term.Bitstring.matchInteger_byte b bs (Lynx.Term.Bitstring.valid_aligned _)

private theorem matchEnd_cons (b : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchEnd (bin (b :: rest)) = Bool.false := by
  simp only [bin, Lynx.Term.Bitstring.matchEnd, Lynx.Term.Bitstring.bitSize]
  have hsz : (ByteArray.mk (b :: rest).toArray).size = rest.length + 1 := by simp [ByteArray.size]
  simp [hsz]

private theorem match_u32_big (n : Nat) (tail : List UInt8) (hn : n < 2 ^ 32) :
    Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes n ++ tail)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer n, bin tail) := by
  have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes n) tail (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
  rw [u32BeBytes_foldl n hn] at h; exact h

private theorem match_u16_big (n : Nat) (tail : List UInt8) (hn : n < 2 ^ 16) :
    Lynx.Term.Bitstring.matchInteger (bin (u16BeBytes n ++ tail)) (.integer 16) 1 Bool.false Bool.false =
      some (.integer n, bin tail) := by
  have h := Lynx.Term.Bitstring.matchInteger_bytes (u16BeBytes n) tail (Lynx.Term.Bitstring.valid_aligned _) 16 (by simp [u16BeBytes])
  rw [u16BeBytes_foldl n hn] at h; exact h

private theorem nul_free_find_nul (s : List UInt8) (tail : List UInt8) (idx : Nat)
    (hnf : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin s) = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«find_nul/2» (bin (s ++ (0 : UInt8) :: tail)) (.integer idx) =
      .ok (.tuple #[.atom "found", .integer (idx + s.length)]) := by
  induction s generalizing idx with
  | nil =>
    simp only [List.nil_append, List.length_nil]
    rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«find_nul/2»]
    have hmi := matchInteger_byte_bin (0 : UInt8) tail
    have hmt := matchTail_aligned tail
    simp [hmi, hmt, Lynx.Term.Bitstring.extract]
  | cons b rest ih =>
    cases hb : b.toNat with
    | zero =>
      rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»] at hnf
      have hmi := matchInteger_byte_bin b rest
      have hmt := matchTail_aligned rest
      simp [hmi, hb, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract] at hnf
    | succ m =>
      have hnf_rest : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rest) = .ok Lynx.Term.true := by
        rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»] at hnf
        have hmi := matchInteger_byte_bin b rest
        have hmt := matchTail_aligned rest
        simp [hmi, hb, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract] at hnf
        exact hnf
      rw [List.cons_append, Elixir.Zeroconf.Bonjour.Wire.Frame.«find_nul/2»]
      have hmi := matchInteger_byte_bin b (rest ++ (0 : UInt8) :: tail)
      have hmt := matchTail_aligned (rest ++ (0 : UInt8) :: tail)
      have hidx : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
      simp only [hmi, hb, hmt, Lynx.Term.Bitstring.extract, Erlang.erlang.«+/2», bind, Except.bind, hidx]
      rw [ih (idx + 1) hnf_rest]
      have hsum : ((idx + 1 : Nat) : Int) + (rest.length : Int) = (idx : Int) + ((rest.length + 1 : Nat) : Int) := by omega
      have hlen_c : (b :: rest).length = rest.length + 1 := rfl
      rw [hlen_c]
      simpa [Int.natCast_add] using
        congrArg (fun x : Int => (Except.ok (Lynx.Term.tuple #[.atom "found", .integer x]) : Except Lynx.Exception Lynx.Term)) hsum

private theorem take_cstring_nul_free (s tail : List UInt8)
    (hnf : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin s) = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«take_cstring/1» (bin (s ++ (0 : UInt8) :: tail)) =
      .ok (.tuple #[.atom "ok", bin s, bin tail]) := by
  have hfn := nul_free_find_nul s tail 0 hnf
  simp only [Int.ofNat_zero, Int.zero_add] at hfn
  have hmb := matchBinary_prefix (s ++ (0 : UInt8) :: tail) s.length (by simp)
  have htake : (s ++ (0 : UInt8) :: tail).take s.length = s := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdrop : (s ++ (0 : UInt8) :: tail).drop s.length = (0 : UInt8) :: tail := by
    rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  rw [htake, hdrop] at hmb
  have hmi0 := matchInteger_byte_bin (0 : UInt8) tail
  have hmt := matchTail_aligned tail
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_cstring/1», hfn, hmb, hmi0, hmt,
    Lynx.Term.Bitstring.extract]

private theorem integerSegment_u32_1 :
    Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes 1)) := rfl

private theorem integerSegment_zero_byte :
    Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false = .ok (bin [0]) := rfl

private theorem integerSegment_zero_u16 :
    Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 16) 1 Bool.false = .ok (bin [0, 0]) := rfl

private theorem wrap_frame_bytes (opn fn rn : Nat) (ctx body : List UInt8)
    (ho : opn < 2 ^ 32) (hf : fn < 2 ^ 32) (hr : rn < 2 ^ 32)
    (hctx : ctx.length = 8) (hbody : body.length < 2 ^ 32) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
      (.integer opn) (.integer fn) (bin ctx) (.integer rn) (bin body) =
      .ok (.tuple #[.atom "ok",
        bin ((u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn) ++ body)]) := by
  have hctx_seg := binarySegment_exact8 ctx hctx
  have hdmax : (body.length : Int) ≤ 4294967295 := by omega
  have hfmax : (fn : Int) ≤ 4294967295 := by omega
  have homax : (opn : Int) ≤ 4294967295 := by omega
  have hrmax : (rn : Int) ≤ 4294967295 := by omega
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«version/0»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»,
    Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
    hctx, hdmax, hfmax, homax, hrmax, integerSegment_u32_1, integerSegment_u32_big, hctx_seg,
    binarySegment_all_bin, append_bin, Except.bind, List.append_assoc]

private theorem header_take_wrapped (opn fn rn : Nat) (ctx body : List UInt8)
    (ho : opn < 2 ^ 32) (hf : fn < 2 ^ 32) (hr : rn < 2 ^ 32)
    (hctx : ctx.length = 8) (hbody : body.length < 2 ^ 32) :
    Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»
      (bin ((u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn) ++ body)) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin ctx),
          (.atom "reg_index", .integer rn)],
        bin body]) := by
  let s4 : List UInt8 := u32BeBytes rn ++ body
  let s3 : List UInt8 := ctx ++ s4
  let s2 : List UInt8 := u32BeBytes opn ++ s3
  let s1 : List UInt8 := u32BeBytes fn ++ s2
  let s0 : List UInt8 := u32BeBytes body.length ++ s1
  let joined : List UInt8 := u32BeBytes 1 ++ s0
  have hjoin : (u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn) ++ body = joined := by
    simp [joined, s0, s1, s2, s3, s4, List.append_assoc]
  rw [hjoin]
  have hnot_lt28 : ¬ (joined.length : Int) < 28 := by
    simp [joined, s0, s1, s2, s3, s4, u32BeBytes, hctx]; omega
  have hmi0 := match_u32_big 1 s0 (by decide)
  have hmi1 := match_u32_big body.length s1 hbody
  have hmi2 := match_u32_big fn s2 hf
  have hmi3 := match_u32_big opn s3 ho
  have hmb : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer 8) 8 = some (bin ctx, bin s4) := by
    have h := matchBinary_prefix s3 8 (by simp [s3, hctx])
    have ht : s3.take 8 = ctx := by
      rw [show s3 = ctx ++ s4 from rfl, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hd' : s3.drop 8 = s4 := by
      rw [show s3 = ctx ++ s4 from rfl, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi4 := match_u32_big rn body hr
  rw [Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»]
  simp [is_binary_bin, byte_size_bin, hnot_lt28]
  simp [joined, s0, s1, s2, s3, s4, hmi0, hmi1, hmi2, hmi3, hmb, hmi4, matchTail_aligned, Lynx.Term.Bitstring.extract]

private theorem encode_reply_of_payload (reply out : Lynx.Term) (opn : Nat)
    (cb payload tb : List UInt8)
    (henc_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1» reply =
      .ok (.tuple #[.atom "ok", .integer opn, bin payload]))
    (hwrap : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer opn) (.integer 2)
      (bin cb) (.integer 0) (bin (payload ++ tb)) = .ok (.tuple #[.atom "ok", out])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply/5» reply (bin cb) (.integer 0) (.integer 2) (bin tb) =
      .ok (.tuple #[.atom "ok", out]) := by
  simp only [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply/5», is_binary_bin, henc_p,
    binarySegment_all_bin, append_bin, Except.bind, bind, Lynx.Term.true]
  exact hwrap

private theorem take_rr_with_ttl_trailing (rtn rcn ttln : Nat) (rdb tb : List UInt8)
    (hrt : rtn < 2 ^ 16) (hrc : rcn < 2 ^ 16) (hrd : rdb.length < 2 ^ 16) (httl : ttln < 2 ^ 32) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«take_rr_with_ttl/1»
      (bin ((u16BeBytes rtn ++ u16BeBytes rcn ++ u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln) ++ tb)) =
      .ok (.tuple #[.atom "ok", .integer rtn, .integer rcn, bin rdb, .integer ttln, bin tb]) := by
  let r4 : List UInt8 := u32BeBytes ttln ++ tb
  let r3 : List UInt8 := rdb ++ r4
  let r2 : List UInt8 := u16BeBytes rdb.length ++ r3
  let r1 : List UInt8 := u16BeBytes rcn ++ r2
  let r0 : List UInt8 := u16BeBytes rtn ++ r1
  have hjoin : (u16BeBytes rtn ++ u16BeBytes rcn ++ u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln) ++ tb = r0 := by
    simp [r0, r1, r2, r3, r4, List.append_assoc]
  rw [hjoin]
  have hmi_rt := match_u16_big rtn r1 hrt
  have hmi_rc := match_u16_big rcn r2 hrc
  have hmi_rdl := match_u16_big rdb.length r3 hrd
  have hmb_rd : Lynx.Term.Bitstring.matchBinary (bin r3) (.integer rdb.length) 8 =
      some (bin rdb, bin r4) := by
    have h := matchBinary_prefix r3 rdb.length (by simp [r3])
    have ht : r3.take rdb.length = rdb := by
      rw [show r3 = rdb ++ r4 from rfl, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hd' : r3.drop rdb.length = r4 := by
      rw [show r3 = rdb ++ r4 from rfl, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi_ttl := match_u32_big ttln tb httl
  have hge : (rdb.length : Int) + 4 ≤ (r3.length : Int) := by simp [r3, r4, u32BeBytes]; omega
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_rr_with_ttl/1»,
    r0, hmi_rt, r1, hmi_rc, r2, hmi_rdl, matchTail_aligned, hmb_rd, r4, hmi_ttl,
    Lynx.Term.Bitstring.extract, byte_size_bin, hge]

-- 1. enumeration_reply (op 64)

theorem enumeration_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error domain trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_reply_roundtrip_with_trailing_tlvs:requires/6»
        ctx flags ifi error domain trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_reply_roundtrip_with_trailing_tlvs:ensures/6»
        ctx flags ifi error domain trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_reply_roundtrip_with_trailing_tlvs:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, hdb⟩, hdnf⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez dbytes dtr dv tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hdtr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 13 + db.length + tb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  let payload : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ db ++ [(0 : UInt8)]
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 13 + db.length + tb.length := by
    simp [fullPayload, payload, u32BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "enumeration_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "domain", bin db)]]) =
      .ok (.tuple #[.atom "ok", .integer 64, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, helo, hehi, hdnf, integerSegment_u32_big, hs32,
      integerSegment_zero_byte, binarySegment_all_bin, append_bin, Except.bind, payload, List.append_assoc]
  have hwrap := wrap_frame_bytes 64 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 64 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t2 : List UInt8 := db ++ (0 : UInt8) :: tb
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ t2
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, t2, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez t2 helo hehi
  have hcs := take_cstring_nul_free db tb hdnf
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 64) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "enumeration_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "domain", bin db)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      hmi_f, t0, hmi_i, t1, hmi_e, t2, hcs, matchTail_aligned, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_reply_roundtrip_with_trailing_tlvs:ensures/6»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin db) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_reply_roundtrip_with_trailing_tlvs:ensures/6»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, hdec_rep]

-- 2. reg_service_reply (op 65)

theorem reg_service_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error name regtype domain trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_reply_roundtrip_with_trailing_tlvs:requires/8»
        ctx flags ifi error name regtype domain trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_reply_roundtrip_with_trailing_tlvs:ensures/8»
        ctx flags ifi error name regtype domain trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_reply_roundtrip_with_trailing_tlvs:requires/8»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, hnb⟩, hnnf⟩, hrb⟩, hrnf⟩, hdb⟩, hdnf⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases regtype <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez nbytes ntr nv rbytes rtr rv dbytes dtr dv tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrtr : rtr = 0 := by rcases rtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hntr; subst hrtr; subst hdtr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rbytes with ⟨⟨rb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 15 + nb.length + rb.length + db.length + tb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rb) = .ok Lynx.Term.true at hrnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  let dTail : List UInt8 := db ++ (0 : UInt8) :: tb
  let rTail : List UInt8 := rb ++ (0 : UInt8) :: dTail
  let nTail : List UInt8 := nb ++ (0 : UInt8) :: rTail
  let payload : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ nb ++ [(0 : UInt8)] ++ rb ++ [(0 : UInt8)] ++ db ++ [(0 : UInt8)]
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 15 + nb.length + rb.length + db.length + tb.length := by
    simp [fullPayload, payload, u32BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "reg_service_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "name", bin nb), (.atom "regtype", bin rb), (.atom "domain", bin db)]]) =
      .ok (.tuple #[.atom "ok", .integer 65, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, helo, hehi, hnnf, hrnf, hdnf, integerSegment_u32_big, hs32,
      integerSegment_zero_byte, binarySegment_all_bin, append_bin, Except.bind, payload, List.append_assoc]
  have hwrap := wrap_frame_bytes 65 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 65 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ nTail
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, nTail, rTail, dTail, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez nTail helo hehi
  have hcs1 := take_cstring_nul_free nb rTail hnnf
  have hcs2 := take_cstring_nul_free rb dTail hrnf
  have hcs3 := take_cstring_nul_free db tb hdnf
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 65) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "reg_service_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "name", bin nb), (.atom "regtype", bin rb), (.atom "domain", bin db)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_service_triplet/5»,
      hmi_f, t0, hmi_i, t1, hmi_e, nTail, hcs1, rTail, hcs2, dTail, hcs3,
      matchTail_aligned, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_reply_roundtrip_with_trailing_tlvs:ensures/8»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin nb) (bin rb) (bin db) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_reply_roundtrip_with_trailing_tlvs:ensures/8»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, hdec_rep]

-- 3. browse_reply (op 66)

theorem browse_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error name regtype domain trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_reply_roundtrip_with_trailing_tlvs:requires/8»
        ctx flags ifi error name regtype domain trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_reply_roundtrip_with_trailing_tlvs:ensures/8»
        ctx flags ifi error name regtype domain trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_reply_roundtrip_with_trailing_tlvs:requires/8»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, hnb⟩, hnnf⟩, hrb⟩, hrnf⟩, hdb⟩, hdnf⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases regtype <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez nbytes ntr nv rbytes rtr rv dbytes dtr dv tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrtr : rtr = 0 := by rcases rtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hntr; subst hrtr; subst hdtr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rbytes with ⟨⟨rb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 15 + nb.length + rb.length + db.length + tb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rb) = .ok Lynx.Term.true at hrnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  let dTail : List UInt8 := db ++ (0 : UInt8) :: tb
  let rTail : List UInt8 := rb ++ (0 : UInt8) :: dTail
  let nTail : List UInt8 := nb ++ (0 : UInt8) :: rTail
  let payload : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ nb ++ [(0 : UInt8)] ++ rb ++ [(0 : UInt8)] ++ db ++ [(0 : UInt8)]
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 15 + nb.length + rb.length + db.length + tb.length := by
    simp [fullPayload, payload, u32BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "browse_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "name", bin nb), (.atom "regtype", bin rb), (.atom "domain", bin db)]]) =
      .ok (.tuple #[.atom "ok", .integer 66, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, helo, hehi, hnnf, hrnf, hdnf, integerSegment_u32_big, hs32,
      integerSegment_zero_byte, binarySegment_all_bin, append_bin, Except.bind, payload, List.append_assoc]
  have hwrap := wrap_frame_bytes 66 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 66 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ nTail
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, nTail, rTail, dTail, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez nTail helo hehi
  have hcs1 := take_cstring_nul_free nb rTail hnnf
  have hcs2 := take_cstring_nul_free rb dTail hrnf
  have hcs3 := take_cstring_nul_free db tb hdnf
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 66) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "browse_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "name", bin nb), (.atom "regtype", bin rb), (.atom "domain", bin db)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_service_triplet/5»,
      hmi_f, t0, hmi_i, t1, hmi_e, nTail, hcs1, rTail, hcs2, dTail, hcs3,
      matchTail_aligned, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_reply_roundtrip_with_trailing_tlvs:ensures/8»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin nb) (bin rb) (bin db) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_reply_roundtrip_with_trailing_tlvs:ensures/8»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, hdec_rep]

-- 4. resolve_reply (op 67)

theorem resolve_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error fullname target port txt_record trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_reply_roundtrip_with_trailing_tlvs:requires/9»
        ctx flags ifi error fullname target port txt_record trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_reply_roundtrip_with_trailing_tlvs:ensures/9»
        ctx flags ifi error fullname target port txt_record trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_reply_roundtrip_with_trailing_tlvs:requires/9»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, hfb⟩, hfnf⟩, hgb⟩, hgnf⟩, hp⟩, hp0⟩, hpmax⟩, hxb⟩, hxmax⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases fullname <;> simp [Erlang.erlang.«is_binary/1»] at hfb
  cases target <;> simp [Erlang.erlang.«is_binary/1»] at hgb
  cases port <;> simp [Erlang.erlang.«is_integer/1»] at hp
  cases txt_record <;> simp [Erlang.erlang.«is_binary/1»] at hxb
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez fbytes ftr fv gbytes gtr gv pv xbytes xtr xv tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hftr : ftr = 0 := by rcases ftr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hfb
  have hgtr : gtr = 0 := by rcases gtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hgb
  have hxtr : xtr = 0 := by rcases xtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hxb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hftr; subst hgtr; subst hxtr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi hp0 hpmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hxmax hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases fbytes with ⟨⟨fb⟩⟩
  rcases gbytes with ⟨⟨gb⟩⟩
  rcases xbytes with ⟨⟨xb⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hx_lt : xb.length < 2 ^ 16 := by simp [ByteArray.size] at hxmax; omega
  have hnot_xb_big : ¬ (65535 : Int) < (xb.length : Int) := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hp_lt : pn < 2 ^ 16 := by omega
  have hbody_lt : 18 + fb.length + gb.length + xb.length + tb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin fb) = .ok Lynx.Term.true at hfnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin gb) = .ok Lynx.Term.true at hgnf
  let pt1 : List UInt8 := u16BeBytes xb.length ++ (xb ++ tb)
  let ptTail : List UInt8 := u16BeBytes pn ++ pt1
  let gTail : List UInt8 := gb ++ (0 : UInt8) :: ptTail
  let fTail : List UInt8 := fb ++ (0 : UInt8) :: gTail
  let payload : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++
      fb ++ [(0 : UInt8)] ++ gb ++ [(0 : UInt8)] ++ u16BeBytes pn ++ u16BeBytes xb.length ++ xb
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 18 + fb.length + gb.length + xb.length + tb.length := by
    simp [fullPayload, payload, u32BeBytes, u16BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "resolve_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "fullname", bin fb), (.atom "target", bin gb),
          (.atom "port", .integer pn), (.atom "txt_record", bin xb)]]) =
      .ok (.tuple #[.atom "ok", .integer 67, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_xb_big, hfmax, himax, helo, hehi, hpmax, hfnf, hgnf,
      integerSegment_u32_big, hs32, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, payload, List.append_assoc]
  have hwrap := wrap_frame_bytes 67 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 67 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ fTail
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, fTail, gTail, ptTail, pt1, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez fTail helo hehi
  have hcs1 := take_cstring_nul_free fb gTail hfnf
  have hcs2 := take_cstring_nul_free gb ptTail hgnf
  have hmi_p := match_u16_big pn pt1 hp_lt
  have hmi_xl := match_u16_big xb.length (xb ++ tb) hx_lt
  have hmb_x : Lynx.Term.Bitstring.matchBinary (bin (xb ++ tb)) (.integer xb.length) 8 =
      some (bin xb, bin tb) := by
    have h := matchBinary_prefix (xb ++ tb) xb.length (by simp)
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append] at h
    exact h
  have hge_x : (xb.length : Int) ≤ (xb.length : Int) + (tb.length : Int) := by omega
  have hdec_pt : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_port_and_txt/1» (bin ptTail) =
      .ok (.tuple #[.atom "ok", .integer pn, bin xb, bin tb]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_port_and_txt/1»,
      ptTail, hmi_p, pt1, hmi_xl, matchTail_aligned, hmb_x, Lynx.Term.Bitstring.extract, byte_size_bin, hge_x]
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 67) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "resolve_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "fullname", bin fb), (.atom "target", bin gb),
          (.atom "port", .integer pn), (.atom "txt_record", bin xb)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      hmi_f, t0, hmi_i, t1, hmi_e, fTail, hcs1, gTail, hcs2, hdec_pt,
      matchTail_aligned, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_reply_roundtrip_with_trailing_tlvs:ensures/9»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin fb) (bin gb) (.integer pn) (bin xb) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_reply_roundtrip_with_trailing_tlvs:ensures/9»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, hdec_rep]

-- 5. query_reply (op 68)

theorem query_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error name rr_type rr_class rdata ttl trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«query_reply_roundtrip_with_trailing_tlvs:requires/10»
        ctx flags ifi error name rr_type rr_class rdata ttl trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«query_reply_roundtrip_with_trailing_tlvs:ensures/10»
        ctx flags ifi error name rr_type rr_class rdata ttl trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«query_reply_roundtrip_with_trailing_tlvs:requires/10»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, hnb⟩, hnnf⟩, ht⟩, ht0⟩, htmax⟩, hc⟩, hc0⟩, hcmax⟩, hrb⟩, hrmax⟩,
    httl⟩, httl0⟩, httlmax⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at ht
  cases rr_class <;> simp [Erlang.erlang.«is_integer/1»] at hc
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases ttl <;> simp [Erlang.erlang.«is_integer/1»] at httl
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez nbytes ntr nv rt rc rdbytes rdtr rdv tv tbytes ttr tlv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrdtr : rdtr = 0 := by rcases rdtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hntr; subst hrdtr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi ht0 htmax hc0 hcmax httl0 httlmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hrmax hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨rtn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨rcn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  obtain ⟨ttln, rfl⟩ := Int.eq_ofNat_of_zero_le httl0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rdbytes with ⟨⟨rdb⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hrd_lt : rdb.length < 2 ^ 16 := by simp [ByteArray.size] at hrmax; omega
  have hnot_rdb_big : ¬ (65535 : Int) < (rdb.length : Int) := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hrt_lt : rtn < 2 ^ 16 := by omega
  have hrc_lt : rcn < 2 ^ 16 := by omega
  have httl_lt : ttln < 2 ^ 32 := by omega
  have hbody_lt : 23 + nb.length + rdb.length + tb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  let rrPart : List UInt8 := u16BeBytes rtn ++ u16BeBytes rcn ++ u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln
  let payload : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ nb ++ (0 : UInt8) :: rrPart
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 23 + nb.length + rdb.length + tb.length := by
    simp [fullPayload, payload, rrPart, u32BeBytes, u16BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "query_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "name", bin nb), (.atom "rr_type", .integer rtn),
          (.atom "rr_class", .integer rcn), (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]) =
      .ok (.tuple #[.atom "ok", .integer 68, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_rdb_big, hfmax, himax, helo, hehi, htmax, hcmax, httlmax, hnnf,
      integerSegment_u32_big, hs32, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, payload, rrPart, List.append_assoc]
  have hwrap := wrap_frame_bytes 68 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 68 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t2 : List UInt8 := nb ++ (0 : UInt8) :: (rrPart ++ tb)
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ t2
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, t2, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez t2 helo hehi
  have hcs := take_cstring_nul_free nb (rrPart ++ tb) hnnf
  have hrr := take_rr_with_ttl_trailing rtn rcn ttln rdb tb hrt_lt hrc_lt hrd_lt httl_lt
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 68) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "query_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "name", bin nb), (.atom "rr_type", .integer rtn),
          (.atom "rr_class", .integer rcn), (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]]) := by
    have hrr' : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_rr_with_ttl/1» (bin (rrPart ++ tb)) =
        .ok (.tuple #[.atom "ok", .integer rtn, .integer rcn, bin rdb, .integer ttln, bin tb]) := hrr
    have hmi_i' : Lynx.Term.Bitstring.matchInteger (bin t0) (.integer 32) 1 Bool.false Bool.false =
        some (.integer in_, bin t1) := hmi_i
    have hmi_e' : Lynx.Term.Bitstring.matchInteger (bin t1) (.integer 32) 1 Bool.true Bool.false =
        some (.integer ez, bin t2) := hmi_e
    have hcs' : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_cstring/1» (bin t2) =
        .ok (.tuple #[.atom "ok", bin nb, bin (rrPart ++ tb)]) := hcs
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      hmi_f, hmi_i', hmi_e', hcs', hrr', matchTail_aligned, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«query_reply_roundtrip_with_trailing_tlvs:ensures/10»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin nb) (.integer rtn) (.integer rcn) (bin rdb) (.integer ttln) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«query_reply_roundtrip_with_trailing_tlvs:ensures/10»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, hdec_rep]

-- 6. reg_record_reply (op 69)

theorem reg_record_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_reply_roundtrip_with_trailing_tlvs:requires/5»
        ctx flags ifi error trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_reply_roundtrip_with_trailing_tlvs:ensures/5»
        ctx flags ifi error trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_reply_roundtrip_with_trailing_tlvs:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 12 + tb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let payload : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez)
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 12 + tb.length := by simp [fullPayload, payload, u32BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "reg_record_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez)]]) =
      .ok (.tuple #[.atom "ok", .integer 69, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1»,
      hfmax, himax, helo, hehi, integerSegment_u32_big, hs32, append_bin, Except.bind, payload, List.append_assoc]
  have hwrap := wrap_frame_bytes 69 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 69 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ tb
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez tb helo hehi
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 69) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "reg_record_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      hmi_f, t0, hmi_i, t1, hmi_e, matchTail_aligned, Lynx.Term.Bitstring.extract]
  have h12 : (fullPayload.length : Int) = 12 + (tb.length : Int) := by omega
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_reply_roundtrip_with_trailing_tlvs:ensures/5»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_reply_roundtrip_with_trailing_tlvs:ensures/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, h12, hdec_rep]

-- 7. addrinfo_reply (op 72)

theorem addrinfo_reply_roundtrip_with_trailing_tlvs
    (ctx flags ifi error hostname rr_type rr_class rdata ttl trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_reply_roundtrip_with_trailing_tlvs:requires/10»
        ctx flags ifi error hostname rr_type rr_class rdata ttl trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_reply_roundtrip_with_trailing_tlvs:ensures/10»
        ctx flags ifi error hostname rr_type rr_class rdata ttl trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_reply_roundtrip_with_trailing_tlvs:requires/10»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, hhb⟩, hhnf⟩, ht⟩, ht0⟩, htmax⟩, hc⟩, hc0⟩, hcmax⟩, hrb⟩, hrmax⟩,
    httl⟩, httl0⟩, httlmax⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases hostname <;> simp [Erlang.erlang.«is_binary/1»] at hhb
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at ht
  cases rr_class <;> simp [Erlang.erlang.«is_integer/1»] at hc
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases ttl <;> simp [Erlang.erlang.«is_integer/1»] at httl
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez hbytes htr hv rt rc rdbytes rdtr rdv tv tbytes ttr tlv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hhtr : htr = 0 := by rcases htr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hhb
  have hrdtr : rdtr = 0 := by rcases rdtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hhtr; subst hrdtr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi ht0 htmax hc0 hcmax httl0 httlmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hrmax hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨rtn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨rcn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  obtain ⟨ttln, rfl⟩ := Int.eq_ofNat_of_zero_le httl0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases hbytes with ⟨⟨hb⟩⟩
  rcases rdbytes with ⟨⟨rdb⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hrd_lt : rdb.length < 2 ^ 16 := by simp [ByteArray.size] at hrmax; omega
  have hnot_rdb_big : ¬ (65535 : Int) < (rdb.length : Int) := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hrt_lt : rtn < 2 ^ 16 := by omega
  have hrc_lt : rcn < 2 ^ 16 := by omega
  have httl_lt : ttln < 2 ^ 32 := by omega
  have hbody_lt : 23 + hb.length + rdb.length + tb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin hb) = .ok Lynx.Term.true at hhnf
  let rrPart : List UInt8 := u16BeBytes rtn ++ u16BeBytes rcn ++ u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln
  let payload : List UInt8 :=
    u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ hb ++ (0 : UInt8) :: rrPart
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 23 + hb.length + rdb.length + tb.length := by
    simp [fullPayload, payload, rrPart, u32BeBytes, u16BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "addrinfo_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "hostname", bin hb), (.atom "rr_type", .integer rtn),
          (.atom "rr_class", .integer rcn), (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]) =
      .ok (.tuple #[.atom "ok", .integer 72, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_rdb_big, hfmax, himax, helo, hehi, htmax, hcmax, httlmax, hhnf,
      integerSegment_u32_big, hs32, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, payload, rrPart, List.append_assoc]
  have hwrap := wrap_frame_bytes 72 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 72 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t2 : List UInt8 := hb ++ (0 : UInt8) :: (rrPart ++ tb)
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ t2
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, t2, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez t2 helo hehi
  have hcs := take_cstring_nul_free hb (rrPart ++ tb) hhnf
  have hrr := take_rr_with_ttl_trailing rtn rcn ttln rdb tb hrt_lt hrc_lt hrd_lt httl_lt
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 72) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "addrinfo_reply", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez),
          (.atom "hostname", bin hb), (.atom "rr_type", .integer rtn),
          (.atom "rr_class", .integer rcn), (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]]) := by
    have hrr' : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_rr_with_ttl/1» (bin (rrPart ++ tb)) =
        .ok (.tuple #[.atom "ok", .integer rtn, .integer rcn, bin rdb, .integer ttln, bin tb]) := hrr
    have hmi_i' : Lynx.Term.Bitstring.matchInteger (bin t0) (.integer 32) 1 Bool.false Bool.false =
        some (.integer in_, bin t1) := hmi_i
    have hmi_e' : Lynx.Term.Bitstring.matchInteger (bin t1) (.integer 32) 1 Bool.true Bool.false =
        some (.integer ez, bin t2) := hmi_e
    have hcs' : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_cstring/1» (bin t2) =
        .ok (.tuple #[.atom "ok", bin hb, bin (rrPart ++ tb)]) := hcs
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      hmi_f, hmi_i', hmi_e', hcs', hrr', matchTail_aligned, Lynx.Term.Bitstring.extract]
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_reply_roundtrip_with_trailing_tlvs:ensures/10»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin hb) (.integer rtn) (.integer rcn) (bin rdb) (.integer ttln) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_reply_roundtrip_with_trailing_tlvs:ensures/10»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, hdec_rep]

-- 8. async_error (op 73)

theorem async_error_reply_roundtrip_with_trailing_tlvs (ctx flags ifi error trailing_tlvs : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«async_error_reply_roundtrip_with_trailing_tlvs:requires/5»
        ctx flags ifi error trailing_tlvs = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«async_error_reply_roundtrip_with_trailing_tlvs:ensures/5»
        ctx flags ifi error trailing_tlvs = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«async_error_reply_roundtrip_with_trailing_tlvs:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    he⟩, helo⟩, hehi⟩, htb⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases error <;> simp [Erlang.erlang.«is_integer/1»] at he
  cases trailing_tlvs <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv ez tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst httr
  simp at hf0 hfmax hi0 himax helo hehi
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 18 + tb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let stub : List UInt8 := [0, 0, 0, 0, 0, 0]
  let payload : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes (s32ToU32 ez) ++ stub
  let fullPayload : List UInt8 := payload ++ tb
  have hfull_len : fullPayload.length = 18 + tb.length := by
    simp [fullPayload, payload, stub, u32BeBytes]; omega
  have hs32 := integerSegment_s32_big ez helo hehi
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»
        (.tuple #[.atom "async_error", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez)]]) =
      .ok (.tuple #[.atom "ok", .integer 73, bin payload]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_reply_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1»,
      hfmax, himax, helo, hehi, integerSegment_u32_big, hs32,
      integerSegment_zero_byte, integerSegment_zero_u16,
      append_bin, Except.bind, payload, stub, List.append_assoc]
  have hwrap := wrap_frame_bytes 73 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_reply_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 73 2 0 cb fullPayload (by decide) (by decide) (by decide) hclen (by omega)
  let t2 : List UInt8 := stub ++ tb
  let t1 : List UInt8 := u32BeBytes (s32ToU32 ez) ++ t2
  let t0 : List UInt8 := u32BeBytes in_ ++ t1
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin fullPayload) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin t0) := by
    rw [show fullPayload = u32BeBytes fn ++ t0 by simp [fullPayload, payload, t0, t1, t2, List.append_assoc]]
    exact match_u32_big fn t0 hf_lt
  have hmi_i := match_u32_big in_ t1 hi_lt
  have hmi_e := matchInteger_s32_big ez t2 helo hehi
  have hdec_rep :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2» (.integer 73) (bin fullPayload) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "error", .integer ez)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply_payload/2»,
      hmi_f, t0, hmi_i, t1, hmi_e, matchTail_aligned, Lynx.Term.Bitstring.extract]
  have h18 : (fullPayload.length : Int) = 18 + (tb.length : Int) := by omega
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«async_error_reply_roundtrip_with_trailing_tlvs:ensures/5»
      (bin cb) (.integer fn) (.integer in_) (.integer ez) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«async_error_reply_roundtrip_with_trailing_tlvs:ensures/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_trailing_tlvs/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_reply/2»]
  simp [Lynx.Term.getMapKeys, byte_size_bin, is_binary_bin, h18, hdec_rep]

end FrameReplyProofs
