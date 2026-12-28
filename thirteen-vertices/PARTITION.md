# 大文件分段回放

单进程全验以 mixed.py、fine.py 或 pins.py 的 replay 为准。partition_audit.py 提供相同整数叶判据的可选分段入口，适合单次核验时限较短的环境。每次仍从根重新读取全部先序分割，并以叶的先序序号从零起按模 n 分组。各段均检查分割的合法性、全域格体积和文件结束位置，只对本段叶调用 verify_actions。

举例，若分 16 段，可依次调用 `python3 -O partition_audit.py mixed 01234 h8d8m.txt 16 0`，将最后的参数逐一改成 1 到 15。文件、模式、角盒族、模数必须相同，所有余数必须恰覆盖一次。比较各次 leaves、mass，并核对 checked 的和等于 leaves、submass 的和等于 mass。单一余数的成功只表明其所含各叶在这个文件内成立，不能单独证明全域。分段不改变其他几何或短证书前提。核验时以实际提交所列文件名为准。
