module

public import Lynx
public import Elixir.Zeroconf.Bonjour.Wire.Header
public import Elixir.Zeroconf.Bonjour.Wire.Frame
public import Elixir.Zeroconf.Bonjour.WireLawsTest

@[expose] public section

namespace FrameRecordProofs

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

private theorem validate_ipc_flags_4_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2» (.integer 4) (.atom "nil") =
      .ok (.atom "ok") := rfl

private theorem validate_ipc_flags_0_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2» (.integer 0) (.atom "nil") =
      .ok (.atom "ok") := rfl

private theorem strip_ctrl_path_false (bs : List UInt8) (fn : Int) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«strip_ctrl_path/3» (bin bs) (.integer fn) (.atom "false") =
      .ok (.tuple #[.atom "ok", bin bs]) := by
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«strip_ctrl_path/3»]

private theorem decode_frame_req (wire body : List UInt8) (fn opn : Int) (cb : List UInt8)
    (rn : Int) (req : Lynx.Term)
    (hop : opn < 64)
    (htake :
      Elixir.Zeroconf.Bonjour.Wire.Header.«take/1» (bin wire) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin cb),
          (.atom "reg_index", .integer rn)],
        bin body]))
    (hdec : Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer opn) (bin body) =
      .ok (.tuple #[.atom "ok", req])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_frame/1» (bin wire) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin cb),
          (.atom "reg_index", .integer rn)],
        req]) := by
  have hnot_ge64 : ¬ (64 : Int) ≤ opn := by omega
  have htake' :
      Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»
        (.bitstring ⟨wire.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin cb),
          (.atom "reg_index", .integer rn)],
        bin body]) := htake
  show Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_frame/1»
      (.bitstring ⟨wire.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = _
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_frame/1»]
  dsimp only
  rw [htake']
  simp only [pure, Except.pure, bind, Except.bind]
  simp [Lynx.Term.getMapKeys, byte_size_bin, hnot_ge64,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request/2»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request/3»,
    strip_ctrl_path_false, is_binary_bin, hdec]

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

private theorem encode_request_noerrsd_of_payload (req out : Lynx.Term) (opn : Nat) (rnTerm : Lynx.Term)
    (cb body : List UInt8)
    (henc_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» req =
      .ok (.tuple #[.atom "ok", .integer opn, bin body]))
    (hwrap : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer opn) (.integer 4)
      (bin cb) rnTerm (bin body) = .ok (.tuple #[.atom "ok", out])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4» req (bin cb) rnTerm (.integer 4) =
      .ok (.tuple #[.atom "ok", out]) := by
  simp only [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil, Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    henc_p, bind, Except.bind, pure, Except.pure, hwrap]

private theorem encode_request_zero_of_payload (req out : Lynx.Term) (opn : Nat) (rnTerm : Lynx.Term)
    (cb body : List UInt8)
    (henc_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» req =
      .ok (.tuple #[.atom "ok", .integer opn, bin body]))
    (hwrap : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer opn) (.integer 0)
      (bin cb) rnTerm (bin body) = .ok (.tuple #[.atom "ok", out])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4» req (bin cb) rnTerm (.integer 0) =
      .ok (.tuple #[.atom "ok", out]) := by
  simp only [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_0_nil, Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    henc_p, bind, Except.bind, pure, Except.pure, hwrap]

-- 1. reg_record (op 2)

theorem reg_record_request_roundtrip_and_datalen
    (ctx reg_index flags ifi fullname rr_type rr_class rdata ttl : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_request_roundtrip_and_datalen:requires/9»
        ctx reg_index flags ifi fullname rr_type rr_class rdata ttl = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_request_roundtrip_and_datalen:ensures/9»
        ctx reg_index flags ifi fullname rr_type rr_class rdata ttl = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_request_roundtrip_and_datalen:requires/9»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hr⟩, hr0⟩, hrmax⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, hnb⟩, hnnf⟩, ht⟩, ht0⟩, htmax⟩, hc⟩, hc0⟩, hcmax⟩, hrb⟩, hrmaxlen⟩,
    httl⟩, httl0⟩, httlmax⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases fullname <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at ht
  cases rr_class <;> simp [Erlang.erlang.«is_integer/1»] at hc
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases ttl <;> simp [Erlang.erlang.«is_integer/1»] at httl
  rename_i cbytes ctr cv r f ifv nbytes ntr nv rt rc rdbytes rdtr rdv tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrdtr : rdtr = 0 := by rcases rdtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  subst hctr; subst hntr; subst hrdtr
  simp at hr0 hrmax hf0 hfmax hi0 himax ht0 htmax hc0 hcmax httl0 httlmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hrmaxlen hlen
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨rtn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨rcn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  obtain ⟨ttln, rfl⟩ := Int.eq_ofNat_of_zero_le httl0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rdbytes with ⟨⟨rdb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hrd_lt : rdb.length < 2 ^ 16 := by simp [ByteArray.size] at hrmaxlen; omega
  have hnot_rdb_big : ¬ (65535 : Int) < (rdb.length : Int) := by omega
  have hr_lt : rn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hrt_lt : rtn < 2 ^ 16 := by omega
  have hrc_lt : rcn < 2 ^ 16 := by omega
  have httl_lt : ttln < 2 ^ 32 := by omega
  have hbody_lt : 19 + nb.length + rdb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let rrTail : List UInt8 :=
    u16BeBytes rtn ++ u16BeBytes rcn ++ u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ nb ++ (0 : UInt8) :: rrTail
  have hbody_len : body.length = 19 + nb.length + rdb.length := by
    simp [body, rrTail, u32BeBytes, u16BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "reg_record", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "fullname", bin nb),
          (.atom "rr_type", .integer rtn), (.atom "rr_class", .integer rcn),
          (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]) =
      .ok (.tuple #[.atom "ok", .integer 2, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_rdb_big, hfmax, himax, htmax, hcmax, httlmax, hnnf,
      integerSegment_u32_big, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, rrTail, List.append_assoc]
  have hwrap := wrap_frame_bytes 2 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 2 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ nb ++ (0 : UInt8) :: rrTail
  let s2 : List UInt8 := nb ++ (0 : UInt8) :: rrTail
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs := take_cstring_nul_free nb rrTail hnnf
  let r1 : List UInt8 := u16BeBytes rcn ++ u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln
  let r2 : List UInt8 := u16BeBytes rdb.length ++ rdb ++ u32BeBytes ttln
  let r3 : List UInt8 := rdb ++ u32BeBytes ttln
  have hmi_rt : Lynx.Term.Bitstring.matchInteger (bin rrTail) (.integer 16) 1 Bool.false Bool.false =
      some (.integer rtn, bin r1) := by
    rw [show rrTail = u16BeBytes rtn ++ r1 by simp [rrTail, r1, List.append_assoc]]
    exact match_u16_big rtn r1 hrt_lt
  have hmi_rc : Lynx.Term.Bitstring.matchInteger (bin r1) (.integer 16) 1 Bool.false Bool.false =
      some (.integer rcn, bin r2) := by
    rw [show r1 = u16BeBytes rcn ++ r2 by simp [r1, r2, List.append_assoc]]
    exact match_u16_big rcn r2 hrc_lt
  have hmi_rdl : Lynx.Term.Bitstring.matchInteger (bin r2) (.integer 16) 1 Bool.false Bool.false =
      some (.integer rdb.length, bin r3) := by
    rw [show r2 = u16BeBytes rdb.length ++ r3 by simp [r2, r3, List.append_assoc]]
    exact match_u16_big rdb.length r3 hrd_lt
  have hmb_rd : Lynx.Term.Bitstring.matchBinary (bin r3) (.integer rdb.length) 8 =
      some (bin rdb, bin (u32BeBytes ttln)) := by
    have h := matchBinary_prefix r3 rdb.length (by simp [r3])
    have ht : r3.take rdb.length = rdb := by
      rw [show r3 = rdb ++ u32BeBytes ttln from rfl, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hd' : r3.drop rdb.length = u32BeBytes ttln := by
      rw [show r3 = rdb ++ u32BeBytes ttln from rfl, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi_ttl : Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes ttln)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer ttln, bin []) := by
    simpa [List.append_nil] using match_u32_big ttln [] httl_lt
  have hr3_len : r3.length = rdb.length + 4 := by simp [r3, u32BeBytes]
  have hdec_rr :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«take_rr_with_ttl/1» (bin rrTail) =
      .ok (.tuple #[.atom "ok", .integer rtn, .integer rcn, bin rdb, .integer ttln, bin []]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_rr_with_ttl/1»,
      hmi_rt, hmi_rc, hmi_rdl, matchTail_aligned, hmb_rd, hmi_ttl,
      Lynx.Term.Bitstring.extract, byte_size_bin, hr3_len]
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 2) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "reg_record", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "fullname", bin nb),
          (.atom "rr_type", .integer rtn), (.atom "rr_class", .integer rcn),
          (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs, hdec_rr]
  have hdec_frame := decode_frame_req _ body 4 2 cb rn _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_request_roundtrip_and_datalen:ensures/9»
      (bin cb) (.integer rn) (.integer fn) (.integer in_) (bin nb) (.integer rtn) (.integer rcn) (bin rdb) (.integer ttln) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_record_request_roundtrip_and_datalen:ensures/9»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 2. add_record (op 10)

theorem add_record_request_roundtrip_and_datalen (ctx reg_index flags rr_type rdata ttl : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«add_record_request_roundtrip_and_datalen:requires/6»
        ctx reg_index flags rr_type rdata ttl = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«add_record_request_roundtrip_and_datalen:ensures/6»
        ctx reg_index flags rr_type rdata ttl = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«add_record_request_roundtrip_and_datalen:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hr⟩, hr0⟩, hrmax⟩, hf⟩, hf0⟩, hfmax⟩,
    ht⟩, ht0⟩, htmax⟩, hrb⟩, hrmaxlen⟩, httl⟩, httl0⟩, httlmax⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at ht
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases ttl <;> simp [Erlang.erlang.«is_integer/1»] at httl
  rename_i cbytes ctr cv r f rt rdbytes rdtr rdv tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hrdtr : rdtr = 0 := by rcases rdtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  subst hctr; subst hrdtr
  simp at hr0 hrmax hf0 hfmax ht0 htmax httl0 httlmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hrmaxlen
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨rtn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨ttln, rfl⟩ := Int.eq_ofNat_of_zero_le httl0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases rdbytes with ⟨⟨rdb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hrd_lt : rdb.length < 2 ^ 16 := by simp [ByteArray.size] at hrmaxlen; omega
  have hnot_rdb_big : ¬ (65535 : Int) < (rdb.length : Int) := by omega
  have hr_lt : rn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hrt_lt : rtn < 2 ^ 16 := by omega
  have httl_lt : ttln < 2 ^ 32 := by omega
  let s3 : List UInt8 := rdb ++ u32BeBytes ttln
  let s2 : List UInt8 := u16BeBytes rdb.length ++ s3
  let s1 : List UInt8 := u16BeBytes rtn ++ s2
  let body : List UInt8 := u32BeBytes fn ++ s1
  have hbody_len : body.length = 12 + rdb.length := by simp [body, s1, s2, s3, u32BeBytes, u16BeBytes]; omega
  have hs3_len : s3.length = rdb.length + 4 := by simp [s3, u32BeBytes]
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "add_record", .map [(.atom "flags", .integer fn),
          (.atom "rr_type", .integer rtn), (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]) =
      .ok (.tuple #[.atom "ok", .integer 10, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_rdb_big, hfmax, htmax, httlmax,
      integerSegment_u32_big, integerSegment_u16_big, binarySegment_all_bin, append_bin, Except.bind,
      body, s1, s2, s3]
  have hwrap := wrap_frame_bytes 10 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 10 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have hmi_f := match_u32_big fn s1 hf_lt
  have hmi_rt := match_u16_big rtn s2 hrt_lt
  have hmi_rdl := match_u16_big rdb.length s3 hrd_lt
  have hmb_rd : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer rdb.length) 8 =
      some (bin rdb, bin (u32BeBytes ttln)) := by
    have h := matchBinary_prefix s3 rdb.length (by simp [s3])
    have ht : s3.take rdb.length = rdb := by
      rw [show s3 = rdb ++ u32BeBytes ttln from rfl, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hd' : s3.drop rdb.length = u32BeBytes ttln := by
      rw [show s3 = rdb ++ u32BeBytes ttln from rfl, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi_ttl : Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes ttln)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer ttln, bin []) := by
    simpa [List.append_nil] using match_u32_big ttln [] httl_lt
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 10) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "add_record", .map [(.atom "flags", .integer fn),
          (.atom "rr_type", .integer rtn), (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      body, hmi_f, s1, hmi_rt, s2, hmi_rdl, matchTail_aligned, hmb_rd, hmi_ttl,
      Lynx.Term.Bitstring.extract, byte_size_bin, hs3_len]
  have hdec_frame := decode_frame_req _ body 4 10 cb rn _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«add_record_request_roundtrip_and_datalen:ensures/6»
      (bin cb) (.integer rn) (.integer fn) (.integer rtn) (bin rdb) (.integer ttln) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«add_record_request_roundtrip_and_datalen:ensures/6»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 3. update_record (op 11)

theorem update_record_request_roundtrip_and_datalen (ctx reg_index flags rdata ttl : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«update_record_request_roundtrip_and_datalen:requires/5»
        ctx reg_index flags rdata ttl = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«update_record_request_roundtrip_and_datalen:ensures/5»
        ctx reg_index flags rdata ttl = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«update_record_request_roundtrip_and_datalen:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hr⟩, hr0⟩, hrmax⟩, hf⟩, hf0⟩, hfmax⟩,
    hrb⟩, hrmaxlen⟩, httl⟩, httl0⟩, httlmax⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases ttl <;> simp [Erlang.erlang.«is_integer/1»] at httl
  rename_i cbytes ctr cv r f rdbytes rdtr rdv tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hrdtr : rdtr = 0 := by rcases rdtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  subst hctr; subst hrdtr
  simp at hr0 hrmax hf0 hfmax httl0 httlmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hrmaxlen
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨ttln, rfl⟩ := Int.eq_ofNat_of_zero_le httl0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases rdbytes with ⟨⟨rdb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hrd_lt : rdb.length < 2 ^ 16 := by simp [ByteArray.size] at hrmaxlen; omega
  have hnot_rdb_big : ¬ (65535 : Int) < (rdb.length : Int) := by omega
  have hr_lt : rn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have httl_lt : ttln < 2 ^ 32 := by omega
  let s2 : List UInt8 := rdb ++ u32BeBytes ttln
  let s1 : List UInt8 := u16BeBytes rdb.length ++ s2
  let body : List UInt8 := u32BeBytes fn ++ s1
  have hbody_len : body.length = 10 + rdb.length := by simp [body, s1, s2, u32BeBytes, u16BeBytes]; omega
  have hs2_len : s2.length = rdb.length + 4 := by simp [s2, u32BeBytes]
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "update_record", .map [(.atom "flags", .integer fn),
          (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]) =
      .ok (.tuple #[.atom "ok", .integer 11, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_rdb_big, hfmax, httlmax,
      integerSegment_u32_big, integerSegment_u16_big, binarySegment_all_bin, append_bin, Except.bind,
      body, s1, s2]
  have hwrap := wrap_frame_bytes 11 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 11 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have hmi_f := match_u32_big fn s1 hf_lt
  have hmi_rdl := match_u16_big rdb.length s2 hrd_lt
  have hmb_rd : Lynx.Term.Bitstring.matchBinary (bin s2) (.integer rdb.length) 8 =
      some (bin rdb, bin (u32BeBytes ttln)) := by
    have h := matchBinary_prefix s2 rdb.length (by simp [s2])
    have ht : s2.take rdb.length = rdb := by
      rw [show s2 = rdb ++ u32BeBytes ttln from rfl, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hd' : s2.drop rdb.length = u32BeBytes ttln := by
      rw [show s2 = rdb ++ u32BeBytes ttln from rfl, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi_ttl : Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes ttln)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer ttln, bin []) := by
    simpa [List.append_nil] using match_u32_big ttln [] httl_lt
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 11) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "update_record", .map [(.atom "flags", .integer fn),
          (.atom "rdata", bin rdb), (.atom "ttl", .integer ttln)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      body, hmi_f, s1, hmi_rdl, matchTail_aligned, hmb_rd, hmi_ttl,
      Lynx.Term.Bitstring.extract, byte_size_bin, hs2_len]
  have hdec_frame := decode_frame_req _ body 4 11 cb rn _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«update_record_request_roundtrip_and_datalen:ensures/5»
      (bin cb) (.integer rn) (.integer fn) (bin rdb) (.integer ttln) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«update_record_request_roundtrip_and_datalen:ensures/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 4. remove_record (op 3)

theorem remove_record_request_roundtrip_and_datalen (ctx reg_index flags : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«remove_record_request_roundtrip_and_datalen:requires/3»
        ctx reg_index flags = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«remove_record_request_roundtrip_and_datalen:ensures/3»
        ctx reg_index flags = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«remove_record_request_roundtrip_and_datalen:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hr⟩, hr0⟩, hrmax⟩, hf⟩, hf0⟩, hfmax⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  rename_i cbytes ctr cv r f
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  subst hctr
  simp at hr0 hrmax hf0 hfmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  rcases cbytes with ⟨⟨cb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hr_lt : rn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  let body : List UInt8 := u32BeBytes fn
  have hbody_len : body.length = 4 := by simp [body, u32BeBytes]
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "remove_record", .map [(.atom "flags", .integer fn)]]) =
      .ok (.tuple #[.atom "ok", .integer 3, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1»,
      hfmax, integerSegment_u32_big, body]
  have hwrap := wrap_frame_bytes 3 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 3 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin []) := by
    simpa [body, List.append_nil] using match_u32_big fn [] hf_lt
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 3) (bin body) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "remove_record", .map [(.atom "flags", .integer fn)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, matchTail_aligned, Lynx.Term.Bitstring.extract]
  have hdec_frame := decode_frame_req _ body 4 3 cb rn _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«remove_record_request_roundtrip_and_datalen:ensures/3»
      (bin cb) (.integer rn) (.integer fn) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«remove_record_request_roundtrip_and_datalen:ensures/3»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin, hbody_len]

-- 5. reconfirm_record (op 9, ipc_flags = 0)

theorem reconfirm_record_request_roundtrip_and_datalen
    (ctx flags ifi fullname rr_type rr_class rdata : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«reconfirm_record_request_roundtrip_and_datalen:requires/7»
        ctx flags ifi fullname rr_type rr_class rdata = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«reconfirm_record_request_roundtrip_and_datalen:ensures/7»
        ctx flags ifi fullname rr_type rr_class rdata = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«reconfirm_record_request_roundtrip_and_datalen:requires/7»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, hnb⟩, hnnf⟩, ht⟩, ht0⟩, htmax⟩, hc⟩, hc0⟩, hcmax⟩, hrb⟩, hrmaxlen⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases fullname <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at ht
  cases rr_class <;> simp [Erlang.erlang.«is_integer/1»] at hc
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  rename_i cbytes ctr cv f ifv nbytes ntr nv rt rc rdbytes rdtr rdv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrdtr : rdtr = 0 := by rcases rdtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  subst hctr; subst hntr; subst hrdtr
  simp at hf0 hfmax hi0 himax ht0 htmax hc0 hcmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hrmaxlen hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨rtn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨rcn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rdbytes with ⟨⟨rdb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hrd_lt : rdb.length < 2 ^ 16 := by simp [ByteArray.size] at hrmaxlen; omega
  have hnot_rdb_big : ¬ (65535 : Int) < (rdb.length : Int) := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hrt_lt : rtn < 2 ^ 16 := by omega
  have hrc_lt : rcn < 2 ^ 16 := by omega
  have hbody_lt : 15 + nb.length + rdb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let r2 : List UInt8 := u16BeBytes rdb.length ++ rdb
  let r1 : List UInt8 := u16BeBytes rcn ++ r2
  let rrTail : List UInt8 := u16BeBytes rtn ++ r1
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ nb ++ (0 : UInt8) :: rrTail
  have hbody_len : body.length = 15 + nb.length + rdb.length := by
    simp [body, rrTail, r1, r2, u32BeBytes, u16BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "reconfirm_record", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "fullname", bin nb),
          (.atom "rr_type", .integer rtn), (.atom "rr_class", .integer rcn),
          (.atom "rdata", bin rdb)]]) =
      .ok (.tuple #[.atom "ok", .integer 9, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_rdb_big, hfmax, himax, htmax, hcmax, hnnf,
      integerSegment_u32_big, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, rrTail, r1, r2, List.append_assoc]
  have hwrap := wrap_frame_bytes 9 0 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_zero_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 9 0 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ nb ++ (0 : UInt8) :: rrTail
  let s2 : List UInt8 := nb ++ (0 : UInt8) :: rrTail
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs := take_cstring_nul_free nb rrTail hnnf
  have hmi_rt := match_u16_big rtn r1 hrt_lt
  have hmi_rc := match_u16_big rcn r2 hrc_lt
  have hmi_rdl := match_u16_big rdb.length rdb hrd_lt
  have hmb_rd : Lynx.Term.Bitstring.matchBinary (bin rdb) (.integer rdb.length) 8 =
      some (bin rdb, bin []) := by
    simpa [List.take_length, List.drop_length] using matchBinary_prefix rdb rdb.length (Nat.le_refl _)
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 9) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "reconfirm_record", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "fullname", bin nb),
          (.atom "rr_type", .integer rtn), (.atom "rr_class", .integer rcn),
          (.atom "rdata", bin rdb)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs,
      rrTail, hmi_rt, r1, hmi_rc, r2, hmi_rdl, byte_size_bin, hmb_rd]
  have hdec_frame := decode_frame_req _ body 0 9 cb 0 _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«reconfirm_record_request_roundtrip_and_datalen:ensures/7»
      (bin cb) (.integer fn) (.integer in_) (bin nb) (.integer rtn) (.integer rcn) (bin rdb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«reconfirm_record_request_roundtrip_and_datalen:ensures/7»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

end FrameRecordProofs
