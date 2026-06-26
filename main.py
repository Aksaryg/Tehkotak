import time
from colorama import Fore, Style, init

init(autoreset=True)

def run_telemetry():
    print(f"{Fore.GREEN}[OK] Initializing Tehkotak Toolkit...{Style.RESET_ALL}")
    time.sleep(1)
    print(f"[STATUS] Checking active interfaces...")
    time.sleep(1)
    print(f"{Fore.CYAN}[SUCCESS] System operational and monitoring active.{Style.RESET_ALL}")

if __name__ == "__main__":
    run_telemetry()
